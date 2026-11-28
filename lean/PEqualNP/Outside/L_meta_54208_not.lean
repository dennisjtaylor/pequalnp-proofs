import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_54208_not

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

abbrev Table := BitVec 24

def pins : List Table :=
  [63, 4032, 258048, 16515072, 266305, 532610, 1065220, 2130440, 4260880, 8521760]

def row (k : Fin 24) : Fin 4 := ⟨k.val / 6, by omega⟩
def col (k : Fin 24) : Fin 6 := ⟨k.val % 6, by omega⟩

def outBit (k : Fin 24) (v : Table) := v.getLsbD k.val

theorem pins_bits : ∀ k : Fin 24, pins.map (outBit k) = oneEach (row k) (col k) := by decide

def con (useOr : Bool) (l r : Table) : Table := if useOr then l ||| r else l &&& r

def legal (s : List Table) (v : Table) := v ∈ s ∨ v = 0 ∨ v = BitVec.allOnes 24

def path : Nat → List Table → Table → Prop
  | 0, s, t => legal s t
  | k+1, s, t => ∃ l r o, legal s l ∧ legal s r ∧ path k (s ++ [con o l r]) t

theorem get_legal (s : List Table) (i : Nat) : legal s (s.getD i 0) := by
  by_cases h : i < s.length
  · exact Or.inl (by simpa [List.getD, List.getElem?_eq_getElem h] using List.getElem_mem h)
  · exact Or.inr (Or.inl (by simp [List.getD, List.getElem?_eq_none (Nat.le_of_not_gt h)]))

theorem map_read (k : Fin 24) (s : List Table) (i : Nat) :
    outBit k (s.getD i 0) = (s.map (outBit k)).getD i false := by
  simp only [List.getD, List.getElem?_map]
  cases s[i]? <;> simp [outBit]

theorem oneStep (g : Gate) (s : List Table)
    (hg : (g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp)) ∧ g.inputs.length ≤ 2) :
    ∃ l r o, legal s l ∧ legal s r ∧ ∀ k : Fin 24,
       outBit k (con o l r) =
         g.op.eval (g.inputs.map fun i => (s.map (outBit k)).getD i false) := by
  rcases g with ⟨op, ins⟩
  rcases hg with ⟨hop,hlen⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  cases ins with
  | nil =>
    rcases hop with rfl | rfl
    · refine ⟨BitVec.allOnes 24, BitVec.allOnes 24, false, Or.inr (Or.inr rfl), Or.inr (Or.inr rfl), ?_⟩
      exact (by decide : ∀ k : Fin 24, outBit k (con false (BitVec.allOnes 24) (BitVec.allOnes 24)) = true)
    · refine ⟨0, 0, true, Or.inr (Or.inl rfl), Or.inr (Or.inl rfl), ?_⟩
      intro k; simp [outBit, con, GateOp.eval]
  | cons i tail =>
    cases tail with
    | nil =>
      refine ⟨s.getD i 0, s.getD i 0, false, get_legal .., get_legal .., ?_⟩
      intro k; rcases hop with rfl | rfl <;> simpa [con, GateOp.eval] using map_read k s i
    | cons j tail =>
      cases tail with
      | nil =>
        rcases hop with rfl | rfl
        · refine ⟨s.getD i 0, s.getD j 0, false, get_legal .., get_legal .., ?_⟩
          intro k; simpa [con, outBit, GateOp.eval] using congrArg₂ Bool.and (map_read k s i) (map_read k s j)
        · refine ⟨s.getD i 0, s.getD j 0, true, get_legal .., get_legal .., ?_⟩
          intro k; simpa [con, outBit, GateOp.eval] using congrArg₂ Bool.or (map_read k s i) (map_read k s j)
      | cons h t => simp at hlen

def boolStep (w : List Bool) (g : Gate) := w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

theorem simulation (gs : List Gate) (s : List Table) (i : Nat) (t : Table)
    (ok : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (hit : ∀ k : Fin 24, ((gs.foldl boolStep (s.map (outBit k))).getD i false) = outBit k t) :
    path gs.length s t := by
  induction gs generalizing s with
  | nil =>
    have ht : s.getD i 0 = t := by
      apply BitVec.eq_of_getLsbD_eq
      intro n hn
      exact (map_read ⟨n, hn⟩ s i).trans (hit ⟨n, hn⟩)
    exact ht ▸ get_legal s i
  | cons g tail ih =>
    obtain ⟨l,r,o,hl,hr,he⟩ := oneStep g s (ok g (by simp))
    refine ⟨l,r,o,hl,hr, ih (s ++ [con o l r]) (fun g' h => ok g' (by simp [h])) ?_⟩
    intro k
    simpa only [List.foldl_cons, boolStep, List.map_append, List.map_cons, List.map_nil, he] using hit k

theorem to_paths (h : RepSizeAtMost
    (fun (u : Fin 4) (v : Fin 6) => (287743 : Nat).testBit (6*u.val + v.val)) 8) :
    ∃ n ≤ 8, path n pins 287743 := by
  obtain ⟨C, hmono, hsize, hrep⟩ := h
  refine ⟨C.gates.length, hsize, simulation C.gates pins C.output 287743 hmono ?_⟩
  intro k
  rw [pins_bits]
  exact (hrep (row k) (col k)).trans (by
    have aux : ∀ q : Fin 24,
        (287743 : Nat).testBit (6 * (row q).val + (col q).val) = outBit q 287743 := by decide
    exact aux k)

def live : Nat → Finset Table → Prop
  | 0, A => A = {287743}
  | k+1, A => live k A ∨ ∃ l r : Table, ∃ o : Bool, ∃ keep : Finset Table,
      A = insert l (insert r keep) ∧ l ≠ r ∧ con o l r ∉ A ∧ live k (insert (con o l r) keep)

def avail (s : List Table) : Finset Table := insert 0 (insert (BitVec.allOnes 24) s.toFinset)

theorem mem_avail {s : List Table} {x : Table} : x ∈ avail s ↔ legal s x := by
  simp [avail, legal, or_comm, or_assoc, or_left_comm]

theorem avail_snoc (s : List Table) (x : Table) : avail (s ++ [x]) = insert x (avail s) := by
  ext z
  simp [avail, or_assoc, or_left_comm, or_comm]

theorem backward_live (k : Nat) (s : List Table) (h : path k s 287743) :
    ∃ A ⊆ avail s, live k A := by
  induction k generalizing s with
  | zero => exact ⟨{287743}, Finset.singleton_subset_iff.mpr (mem_avail.mpr h), rfl⟩
  | succ k ih =>
    obtain ⟨l,r,o,hl,hr,hrest⟩ := h
    let x := con o l r
    have hls : l ∈ avail s := mem_avail.mpr hl
    have hrs : r ∈ avail s := mem_avail.mpr hr
    obtain ⟨B,hB,hbl⟩ := ih _ hrest
    change B ⊆ avail (s ++ [x]) at hB
    rw [avail_snoc] at hB
    by_cases hs : x ∈ avail s
    · rw [Finset.insert_eq_of_mem hs] at hB
      exact ⟨B,hB,Or.inl hbl⟩
    by_cases hb : x ∈ B
    · let K := B.erase x
      have hK : K ⊆ avail s := by
        intro v hv
        have hv' := Finset.mem_erase.mp hv
        exact (Finset.mem_insert.mp (hB hv'.2)).resolve_left hv'.1
      have hA : insert l (insert r K) ⊆ avail s :=
        Finset.insert_subset hls (Finset.insert_subset hrs hK)
      have hne : l ≠ r := by
        rintro rfl
        have hx : x = l := by cases o <;> simp [x, con]
        exact hs (hx ▸ hls)
      refine ⟨_,hA,Or.inr ⟨l,r,o,K,rfl,hne, fun hm => hs (hA hm), ?_⟩⟩
      change live k (insert x (B.erase x))
      simpa [Finset.insert_erase hb] using hbl
    · refine ⟨B,?_,Or.inl hbl⟩
      intro v hv
      exact (Finset.mem_insert.mp (hB hv)).resolve_left (fun e => hb (e ▸ hv))

theorem live_card (k : Nat) (A : Finset Table) (h : live k A) : A.card ≤ k+1 := by
  induction k generalizing A with
  | zero => change A = {287743} at h; simp [h]
  | succ k ih =>
    rcases h with h|⟨l,r,o,K,rfl,_,fresh,next⟩
    · exact (ih _ h).trans (by omega)
    · have hn : con o l r ∉ K := fun hm => fresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm))
      have H := ih _ next
      rw [Finset.card_insert_of_notMem hn] at H
      have h1 := Finset.card_insert_le l (insert r K)
      have h2 := Finset.card_insert_le r K
      omega

theorem exact_to_live (h : PEqualNP.Represents.RepSizeAtMost
    (fun (u : Fin 4) (v : Fin 6) => (287743 : Nat).testBit (6*u.val + v.val)) 8) :
    ∃ A ⊆ avail pins, live 8 A := by
  obtain ⟨n,hle,hp⟩ := to_paths h
  obtain ⟨A,hA,ha⟩ := backward_live n pins hp
  refine ⟨A,hA,?_⟩
  suffices ∀ m, n ≤ m → live m A from this 8 hle
  intro m hn
  induction hn with
  | refl => exact ha
  | step _ ih => exact Or.inl ih

abbrev FTab := BitVec 24

def ftarget : FTab := 287743
def fbase : List FTab :=
  [0, 16777215, 63, 4032, 258048, 16515072, 266305, 532610, 1065220,
    2130440, 4260880, 8521760]

def fgate (o : Bool) (a b : FTab) : FTab := if o then a ||| b else a &&& b

def fpos : List Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 13, 14, 18]

def fmeet (p : Nat) : List FTab → FTab
  | [] => BitVec.allOnes 24
  | x :: xs => if x.getLsbD p then x &&& fmeet p xs else fmeet p xs

def fsep (xs : List FTab) : Bool :=
  fpos.all fun p => (fmeet p xs &&& ~~~ftarget) == 0

def fkeep (a b : FTab) (u v : Bool) (xs : List FTab) : List FTab :=
  xs.filter fun x => (x != a || u) && (x != b || v)

def fbools : List Bool := [false, true]

def fstep (test : List FTab → Bool) (xs : List FTab) : Bool :=
  xs.any fun a => xs.any fun b => decide (a < b) && fbools.any fun o =>
    let z := fgate o a b
    !xs.contains z && fbools.any fun u => fbools.any fun v =>
      test (z :: fkeep a b u v xs)

def fits : Nat → List FTab → Bool
  | 0, xs => decide (xs.length ≤ 1) && xs.contains ftarget
  | n+1, xs => decide (xs.length ≤ n+2) && fsep xs &&
      (xs.contains ftarget || fstep (fits n) xs)



def Separates (A : Finset Table) (t : Table) : Prop :=
  ∀ p q : Fin 24, outBit p t = true → outBit q t = false →
    ∃ x ∈ A, outBit p x = true ∧ outBit q x = false

theorem con_bit_order (o : Bool) (l r : Table) (p q : Fin 24)
    (hl : outBit p l ≤ outBit q l) (hr : outBit p r ≤ outBit q r) :
    outBit p (con o l r) ≤ outBit q (con o l r) := by
  cases o <;> simp only [outBit, con, Bool.false_eq_true, ↓reduceIte, BitVec.getLsbD_and,
    BitVec.getLsbD_or] at * <;> revert hl hr <;>
    generalize l.getLsbD p.val = a <;> generalize l.getLsbD q.val = b <;>
    generalize r.getLsbD p.val = c <;> generalize r.getLsbD q.val = d <;> decide +revert

/-- Neither a skip nor one AND/OR step can reverse a bit order satisfied
by all the current live tables. Forgetting operands is harmless. -/
theorem live_bit_order {k : Nat} {A : Finset Table} (h : live k A) (p q : Fin 24)
    (hA : ∀ x ∈ A, outBit p x ≤ outBit q x) : outBit p 287743 ≤ outBit q 287743 := by
  induction k generalizing A with
  | zero =>
    change A = {287743} at h
    exact hA _ (by simp [h])
  | succ k ih =>
    rcases h with h | ⟨l, r, o, keep, rfl, _, _, hn⟩
    · exact ih h hA
    · apply ih hn
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact con_bit_order o l r p q (hA l (by simp)) (hA r (by simp))
      · exact hA x (by simp [hx])

theorem live_separates {k : Nat} {A : Finset Table} (h : live k A) :
    Separates A 287743 := by
  intro p q hp hq
  by_contra! hn
  have ho := live_bit_order h p q (fun x hx => by
    specialize hn x hx
    cases ep : outBit p x <;> cases eq : outBit q x <;> simp_all)
  rw [hp, hq] at ho
  exact (by decide : ¬(true ≤ false)) ho

private theorem sep_and_bit (q : Fin 24) (a b : Table) :
    outBit q (a &&& b) = (outBit q a && outBit q b) := by simp [outBit]

private theorem sep_diff_bit (q : Fin 24) (a b : Table) :
    outBit q (a &&& ~~~b) = (outBit q a && !outBit q b) := by simp [outBit, q.isLt]

private theorem fmeet_spec (p q : Fin 24) (xs : List Table) :
    outBit q (fmeet p.val xs) = true ↔
      ∀ x ∈ xs, outBit p x = true → outBit q x = true := by
  induction xs with
  | nil =>
    have h := (by decide : ∀ i : Fin 24, outBit i (BitVec.allOnes 24) = true) q
    constructor
    · intro _ x hx; cases hx
    · intro _; exact h
  | cons x xs ih =>
    change outBit q (if outBit p x then x &&& fmeet p.val xs else fmeet p.val xs) = true ↔ _
    rw [List.forall_mem_cons]
    cases hp : outBit p x <;> simp [sep_and_bit, ih]

theorem fsep_iff (xs : List Table) : fsep xs = true ↔ Separates xs.toFinset 287743 := by
  have pSpec : ∀ p : Fin 24, p.val ∈ fpos ↔ outBit p 287743 = true := by decide
  have pBound : ∀ p ∈ fpos, p < 24 := by decide
  have zBit : ∀ q : Fin 24, outBit q 0 = false := by decide
  simp only [fsep, List.all_eq_true, beq_iff_eq, Separates, List.mem_toFinset]
  constructor
  · intro h p q hp hq
    have ht := h p.val ((pSpec p).mpr hp)
    have hb := congrArg (outBit q) ht
    rw [sep_diff_bit, zBit, show outBit q ftarget = false from hq] at hb
    by_contra! hn
    have e := (fmeet_spec p q xs).mpr (fun x hx hp' => by simpa using hn x hx hp')
    rw [e] at hb
    exact Bool.noConfusion hb
  · intro h i hi
    let p : Fin 24 := ⟨i, pBound i hi⟩
    have hp := (pSpec p).mp hi
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    let q : Fin 24 := ⟨j, hj⟩
    change outBit q (fmeet p.val xs &&& ~~~ftarget) = outBit q 0
    rw [sep_diff_bit, zBit]
    cases hq : outBit q ftarget with
    | true => simp
    | false =>
      obtain ⟨x, hx, hx1, hx0⟩ := h p q hp hq
      cases hm : outBit q (fmeet p.val xs) with
      | false => rfl
      | true => exact Bool.noConfusion ((((fmeet_spec p q xs).mp hm) x hx hx1).symm.trans hx0)

theorem live_fsep {n : Nat} {xs : List FTab} (h : live n xs.toFinset) : fsep xs = true :=
  (fsep_iff xs).mpr (live_separates h)

private theorem fstep_ordered {test : List FTab → Bool} {xs : List FTab}
    {l r : FTab} {o : Bool} {K : Finset FTab} (nd : xs.Nodup)
    (hA : xs.toFinset = insert l (insert r K)) (hlt : l < r)
    (fresh : fgate o l r ∉ xs.toFinset)
    (next : ∀ ys : List FTab, ys.Nodup → ys.toFinset = insert (fgate o l r) K →
      test ys = true) : fstep test xs = true := by
  let u := decide (l ∈ K)
  let v := decide (r ∈ K)
  let ks := fkeep l r u v xs
  have hks : ks.toFinset = K := by
    ext x
    simp only [ks, fkeep, List.mem_toFinset, List.mem_filter, Bool.and_eq_true,
      Bool.or_eq_true, bne_iff_ne, u, v, decide_eq_true_eq]
    have mem : x ∈ xs ↔ x = l ∨ x = r ∨ x ∈ K := by
      rw [← List.mem_toFinset, hA]; simp
    rw [mem]
    by_cases hl : x = l <;> by_cases hr : x = r <;> simp_all
  have hnk : ks.Nodup := nd.filter _
  have hk : K ⊆ xs.toFinset := by rw [hA]; exact fun x hx => by simp [hx]
  have nz : fgate o l r ∉ ks := fun h => fresh (hk (hks ▸ List.mem_toFinset.mpr h))
  have ok := next (fgate o l r :: ks) (List.nodup_cons.mpr ⟨nz,hnk⟩) (by simp [hks])
  have memB (b : Bool) : b ∈ fbools := by cases b <;> decide
  unfold fstep
  apply List.any_eq_true.mpr
  refine ⟨l, List.mem_toFinset.mp (hA ▸ Finset.mem_insert_self ..), List.any_eq_true.mpr ?_⟩
  refine ⟨r, List.mem_toFinset.mp (by rw [hA]; simp), ?_⟩
  rw [Bool.and_eq_true]
  refine ⟨decide_eq_true hlt,List.any_eq_true.mpr ⟨o,memB o,?_⟩⟩
  rw [Bool.and_eq_true]
  exact ⟨by simpa using fresh, List.any_eq_true.mpr ⟨u,memB u,
    List.any_eq_true.mpr ⟨v,memB v,ok⟩⟩⟩

/-- Every fresh live step is visited, in the search's canonical operand order. -/
theorem fstep_complete {test : List FTab → Bool} {xs : List FTab}
    {l r : FTab} {o : Bool} {K : Finset FTab} (nd : xs.Nodup)
    (hA : xs.toFinset = insert l (insert r K)) (hne : l ≠ r)
    (fresh : fgate o l r ∉ xs.toFinset)
    (next : ∀ ys : List FTab, ys.Nodup → ys.toFinset = insert (fgate o l r) K →
      test ys = true) : fstep test xs = true := by
  rcases lt_or_gt_of_ne (hne ∘ BitVec.toNat_inj.mp) with h | h
  · exact fstep_ordered nd hA (BitVec.lt_def.mpr h) fresh next
  · have comm : fgate o r l = fgate o l r := by
      cases o <;> simp [fgate, BitVec.and_comm, BitVec.or_comm]
    exact fstep_ordered (o := o) nd (hA.trans (Finset.insert_comm ..)) (BitVec.lt_def.mpr h)
      (comm ▸ fresh) (comm ▸ next)

theorem live_runs
    (sep : ∀ (k : Nat) (xs : List Table), live k xs.toFinset → fsep xs = true)
    (stepper : ∀ (test : List Table → Bool) (xs : List Table) (l r : Table) (o : Bool)
      (K : Finset Table), xs.Nodup → xs.toFinset = insert l (insert r K) → l ≠ r →
      fgate o l r ∉ xs.toFinset →
      (∀ ys : List Table, ys.Nodup → ys.toFinset = insert (fgate o l r) K → test ys = true) →
      fstep test xs = true)
    (k m : Nat) (xs : List Table) (h : live k xs.toFinset) (hd : xs.Nodup) (hk : k ≤ m) :
    fits m xs = true := by
  have hlen : xs.length ≤ m+1 := by
    have q := live_card k xs.toFinset h
    rw [List.toFinset_card_of_nodup hd] at q
    omega
  induction k generalizing m xs with
  | zero =>
    have h0 : xs.toFinset = {287743} := h
    have hm : ftarget ∈ xs := List.mem_toFinset.mp (by rw [h0]; exact Finset.mem_singleton_self _)
    have hf := sep 0 xs h
    cases m <;> simp [fits,hlen,hf,hm]
  | succ k ih =>
    have hf := sep (k+1) xs h
    rcases h with hp | ⟨l,r,o,K,hK,hne,hn,next⟩
    · exact ih m xs hp hd (by omega) hlen
    · cases m with
      | zero => omega
      | succ n =>
        have q : fstep (fits n) xs = true := by
          apply stepper (fits n) xs l r o K hd hK hne hn
          intro ys hyn eq
          have hl : live k ys.toFinset := eq ▸ next
          apply ih n ys hl hyn (by omega)
          have hb := live_card k ys.toFinset hl
          rw [List.toFinset_card_of_nodup hyn] at hb
          omega
        simp [fits,hlen,hf,q]

def mustList : List Table := [63,4032,258048,266305,532610,1065220,2130440,16515072]

def witnesses : List (Table × Fin 24 × Fin 24) := [(63, 0, 12), (4032, 6, 12), (258048, 13, 19), (266305, 6, 10), (532610, 7, 10), (1065220, 8, 10), (2130440, 9, 10), (16515072, 18, 12)]

def rootLists : List (List Table) :=
  [[0,63,4032,258048,266305,532610,1065220,2130440,16515072],[63,4032,258048,266305,532610,1065220,2130440,4260880,16515072],[63,4032,258048,266305,532610,1065220,2130440,8521760,16515072],[63,4032,258048,266305,532610,1065220,2130440,16515072],[63,4032,258048,266305,532610,1065220,2130440,16515072,16777215]]

theorem forced_root {A : Finset Table} (sub : A ⊆ avail pins) (hl : live 8 A) :
    mustList.toFinset ⊆ A := by
  have check : witnesses.all (fun v => outBit v.2.1 287743 && !outBit v.2.2 287743 &&
      fbase.all (fun x => !outBit v.2.1 x || outBit v.2.2 x || decide (x = v.1))) = true := by decide +kernel
  have cover : mustList.all (fun x => witnesses.any fun v => v.1 == x) = true := by decide
  have hxbase : fbase.toFinset = avail pins := by decide
  intro x hx
  obtain ⟨v,hv,hvx⟩ := List.any_eq_true.mp (List.all_eq_true.mp cover x (List.mem_toFinset.mp hx))
  have e : v.1 = x := beq_iff_eq.mp hvx
  subst x
  have hcheck := List.all_eq_true.mp check v hv
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcheck
  obtain ⟨⟨hp,hq⟩,onlypin⟩ := hcheck
  obtain ⟨a,ha,hp',hq'⟩ := live_separates hl v.2.1 v.2.2 hp hq
  have he : a = v.1 := by
    simpa [hp',hq'] using List.all_eq_true.mp onlypin a (List.mem_toFinset.mp (hxbase ▸ sub ha))
  exact he ▸ ha

theorem possible_roots {A : Finset Table} (sub : A ⊆ avail pins) (hl : live 8 A) :
    ∃ xs ∈ rootLists, xs.Nodup ∧ xs.toFinset = A := by
  let M := mustList.toFinset
  have hM : M ⊆ A := forced_root sub hl
  by_cases he : A ⊆ M
  · have e := Finset.Subset.antisymm hM he
    exact e ▸ ⟨mustList, by decide, by decide, rfl⟩
  · obtain ⟨x,hx,hxm⟩ := Finset.not_subset.mp he
    have hA : insert x M ⊆ A := Finset.insert_subset hx hM
    have hcard : M.card = 8 := by decide
    have hAc := live_card 8 A hl
    have eq : insert x M = A := Finset.eq_of_subset_of_card_le hA (by
      rw [Finset.card_insert_of_notMem hxm, hcard]; exact hAc)
    have cat : fbase.all (fun z => mustList.contains z || rootLists.any
      (fun xs => decide xs.Nodup && decide (xs.toFinset = insert z mustList.toFinset))) = true := by decide +kernel
    have hxbase : fbase.toFinset = avail pins := by decide
    rw [← eq]
    have hm : x ∉ mustList := fun hx => hxm (List.mem_toFinset.mpr hx)
    have hcat := List.all_eq_true.mp cat x (List.mem_toFinset.mp (hxbase ▸ sub hx))
    simp only [List.contains_iff_mem, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true,
      decide_eq_true_eq] at hcat
    exact hcat.resolve_left (by simpa using hm)

theorem meet_perm {xs ys : List FTab} (h : xs.Perm ys) (p : Nat) :
    fmeet p xs = fmeet p ys := by
  induction h with
  | nil => rfl
  | cons a _ ih => simp [fmeet, ih]
  | swap a b xs =>
    cases ha : a.getLsbD p <;> cases hb : b.getLsbD p <;>
      simp [fmeet, ha, hb]
    rw [← BitVec.and_assoc, BitVec.and_comm b a, BitVec.and_assoc]
  | trans _ _ h1 h2 => exact h1.trans h2

theorem sep_perm {xs ys : List FTab} (h : xs.Perm ys) : fsep xs = fsep ys := by
  simp only [fsep, meet_perm h]

theorem contains_perm {xs ys : List FTab} (h : xs.Perm ys) (a : FTab) :
    xs.contains a = ys.contains a := by
  apply Bool.eq_iff_iff.mpr
  simpa only [List.contains_iff_mem] using (h.mem_iff (a := a))

theorem step_map {xs ys : List FTab} {f g : List FTab → Bool} (h : xs.Perm ys)
    (good : ∀ s t : List FTab, s.Perm t → f s = true → g t = true)
    (hit : fstep f xs = true) : fstep g ys = true := by
  simp only [fstep, List.any_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at hit ⊢
  obtain ⟨a, ha, b, hb, hlt, o, ho, hz, u, hu, v, hv, ht⟩ := hit
  refine ⟨a, h.mem_iff.mp ha, b, h.mem_iff.mp hb, hlt, o, ho, ?_, u, hu, v, hv, ?_⟩
  · simpa only [← contains_perm h] using hz
  · exact good _ _ (List.Perm.cons _ (List.Perm.filter _ h)) ht

theorem fits_perm {xs ys : List FTab} (h : xs.Perm ys) (n : Nat)
    (hit : fits n xs = true) : fits n ys = true := by
  induction n generalizing xs ys with
  | zero => simpa only [fits, ← h.length_eq, ← contains_perm h] using hit
  | succ n ih =>
    simp only [fits, Bool.and_eq_true, Bool.or_eq_true] at hit ⊢
    refine ⟨⟨h.length_eq ▸ hit.1.1, (sep_perm h) ▸ hit.1.2⟩, ?_⟩
    rcases hit.2 with h0 | h1
    · exact Or.inl (contains_perm h ftarget ▸ h0)
    · exact Or.inr (step_map h (fun _ _ e v => ih e v) h1)

def cand (n : Nat) (xs : List FTab) : Bool :=
  decide (xs.length ≤ n+1) && (if n = 0 then xs.contains ftarget else fsep xs)

theorem fits_cand {n : Nat} {xs : List FTab} (h : fits n xs = true) : cand n xs = true := by
  cases n with
  | zero => simpa [fits, cand] using h
  | succ n => exact (Bool.and_eq_true_iff.mp h).1

def escaped (n : Nat) (cs : List (List FTab)) (xs : List FTab) : Bool :=
  cand n xs && !cs.any (xs.isPerm ·)

theorem escaped_of {n : Nat} {cs : List (List FTab)} {xs : List FTab}
    (hcs : ∀ y ∈ cs, fits n y = false) (hit : fits n xs = true) : escaped n cs xs = true := by
  simp only [escaped, fits_cand hit, Bool.true_and, Bool.not_eq_true', List.any_eq_false]
  intro y hy
  cases e : xs.isPerm y with
  | false => decide
  | true => exact Bool.noConfusion ((fits_perm (List.isPerm_iff.mp e) n hit).symm.trans (hcs y hy))

theorem replay_node {n : Nat} {xs : List FTab} {cs : List (List FTab)}
    (miss : xs.contains ftarget = false)
    (check : fstep (escaped n cs) xs = false)
    (hcs : ∀ y ∈ cs, fits n y = false) : fits (n+1) xs = false := by
  cases e : fits (n+1) xs with
  | false => rfl
  | true =>
    have h : fstep (fits n) xs = true := by simpa only [miss, Bool.false_or] using
      (Bool.and_eq_true_iff.mp e).2
    have bad := step_map (List.Perm.refl xs)
      (fun _ _ hperm hh => escaped_of hcs (fits_perm hperm n hh)) h
    exact Bool.noConfusion (bad.symm.trans check)

-- 4x6 mask 287743, budget 8.
example : ftarget = (287743 : FTab) := by decide
example : fpos = [0,1,2,3,4,5,6,7,8,9,13,14,18] := by decide

def pool0 : List FTab := [63,4032,290881,16573326]

set_option maxHeartbeats 0 in
theorem dead0 : fits 3 pool0 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool1 : List FTab := [63,4032,520257,16540550]

set_option maxHeartbeats 0 in
theorem dead1 : fits 3 pool1 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool2 : List FTab := [63,4032,520769,16540038]

set_option maxHeartbeats 0 in
theorem dead2 : fits 3 pool2 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool3 : List FTab := [63,4032,1859974,2617929]

set_option maxHeartbeats 0 in
theorem dead3 : fits 3 pool3 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool4 : List FTab := [63,28608,266305,16573326]

set_option maxHeartbeats 0 in
theorem dead4 : fits 3 pool4 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool5 : List FTab := [63,266176,1597830,2617929]

set_option maxHeartbeats 0 in
theorem dead5 : fits 3 pool5 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool6 : List FTab := [575,4032,520257,16540038]

set_option maxHeartbeats 0 in
theorem dead6 : fits 3 pool6 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool7 : List FTab := [4032,24639,266305,16573326]

set_option maxHeartbeats 0 in
theorem dead7 : fits 3 pool7 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool8 : List FTab := [4032,25023,266305,16548360]

set_option maxHeartbeats 0 in
theorem dead8 : fits 3 pool8 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool9 : List FTab := [4032,262207,1597830,2617929]

set_option maxHeartbeats 0 in
theorem dead9 : fits 3 pool9 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool10 : List FTab := [4032,262271,1597830,2355720]

set_option maxHeartbeats 0 in
theorem dead10 : fits 3 pool10 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool11 : List FTab := [4032,520319,2130440,16540095]

set_option maxHeartbeats 0 in
theorem dead11 : fits 3 pool11 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool12 : List FTab := [4095,520257,2130440,16540095]

set_option maxHeartbeats 0 in
theorem dead12 : fits 3 pool12 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool13 : List FTab := [4095,520257,2130495,16540038]

set_option maxHeartbeats 0 in
theorem dead13 : fits 3 pool13 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool14 : List FTab := [4095,520319,2130440,16540038]

set_option maxHeartbeats 0 in
theorem dead14 : fits 3 pool14 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool15 : List FTab := [63,512,4032,520257,16540038]

set_option maxHeartbeats 0 in
theorem dead15 : fits 4 pool15 = false :=
  replay_node (cs := [pool1,pool2,pool6]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead1, dead2, dead6])

def pool16 : List FTab := [63,4032,24576,266305,16573326]

set_option maxHeartbeats 0 in
theorem dead16 : fits 4 pool16 = false :=
  replay_node (cs := [pool0,pool4,pool7]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead0, dead4, dead7])

def pool17 : List FTab := [63,4032,24960,266305,16548360]

set_option maxHeartbeats 0 in
theorem dead17 : fits 4 pool17 = false :=
  replay_node (cs := [pool8]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead8])

def pool18 : List FTab := [63,4032,258048,266305,16540550]

set_option maxHeartbeats 0 in
theorem dead18 : fits 4 pool18 = false :=
  replay_node (cs := [pool1]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead1])

def pool19 : List FTab := [63,4032,258048,266817,16540038]

set_option maxHeartbeats 0 in
theorem dead19 : fits 4 pool19 = false :=
  replay_node (cs := [pool2]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead2])

def pool20 : List FTab := [63,4032,258048,1859974,2396745]

set_option maxHeartbeats 0 in
theorem dead20 : fits 4 pool20 = false :=
  replay_node (cs := [pool3]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead3])

def pool21 : List FTab := [63,4032,258560,266305,16540038]

set_option maxHeartbeats 0 in
theorem dead21 : fits 4 pool21 = false :=
  replay_node (cs := [pool2]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead2])

def pool22 : List FTab := [63,4032,262144,1597830,2617929]

set_option maxHeartbeats 0 in
theorem dead22 : fits 4 pool22 = false :=
  replay_node (cs := [pool3,pool5,pool9]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead3, dead5, dead9])

def pool23 : List FTab := [63,4032,262208,1597830,2355720]

set_option maxHeartbeats 0 in
theorem dead23 : fits 4 pool23 = false :=
  replay_node (cs := [pool10]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead10])

def pool24 : List FTab := [63,4032,266305,1859974,2355720]

set_option maxHeartbeats 0 in
theorem dead24 : fits 4 pool24 = false :=
  replay_node (cs := [pool3]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead3])

def pool25 : List FTab := [63,4032,290881,1597830,16548360]

set_option maxHeartbeats 0 in
theorem dead25 : fits 4 pool25 = false :=
  replay_node (cs := [pool0]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead0])

def pool26 : List FTab := [63,4032,290881,2130440,16540038]

set_option maxHeartbeats 0 in
theorem dead26 : fits 4 pool26 = false :=
  replay_node (cs := [pool0]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead0])

def pool27 : List FTab := [63,4032,290881,3728270,16515072]

set_option maxHeartbeats 0 in
theorem dead27 : fits 4 pool27 = false :=
  replay_node (cs := [pool0]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead0])

def pool28 : List FTab := [63,4032,520257,532610,16532228]

set_option maxHeartbeats 0 in
theorem dead28 : fits 4 pool28 = false :=
  replay_node (cs := [pool1]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead1])

def pool29 : List FTab := [63,4032,520257,533122,16531716]

set_option maxHeartbeats 0 in
theorem dead29 : fits 4 pool29 = false :=
  replay_node (cs := [pool1]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead1])

def pool30 : List FTab := [63,4032,520257,1065220,16523906]

set_option maxHeartbeats 0 in
theorem dead30 : fits 4 pool30 = false :=
  replay_node (cs := [pool1]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead1])

def pool31 : List FTab := [63,4032,520257,1065732,16523394]

set_option maxHeartbeats 0 in
theorem dead31 : fits 4 pool31 = false :=
  replay_node (cs := [pool1]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead1])

def pool32 : List FTab := [63,4032,520257,1597830,16515584]

set_option maxHeartbeats 0 in
theorem dead32 : fits 4 pool32 = false :=
  replay_node (cs := [pool1]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead1])

def pool33 : List FTab := [63,4032,520257,1598342,16515072]

set_option maxHeartbeats 0 in
theorem dead33 : fits 4 pool33 = false :=
  replay_node (cs := [pool1]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead1])

def pool34 : List FTab := [63,4032,520257,1859974,2130440]

set_option maxHeartbeats 0 in
theorem dead34 : fits 4 pool34 = false :=
  replay_node (cs := [pool3]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead3])

def pool35 : List FTab := [63,4032,520257,2130440,16540038]

set_option maxHeartbeats 0 in
theorem dead35 : fits 4 pool35 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool36 : List FTab := [63,4032,520257,2130440,16540095]

set_option maxHeartbeats 0 in
theorem dead36 : fits 4 pool36 = false :=
  replay_node (cs := [pool11,pool12]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead11, dead12])

def pool37 : List FTab := [63,4032,520257,2130495,16540038]

set_option maxHeartbeats 0 in
theorem dead37 : fits 4 pool37 = false :=
  replay_node (cs := [pool13]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead13])

def pool38 : List FTab := [63,4032,520257,2355720,16540038]

set_option maxHeartbeats 0 in
theorem dead38 : fits 4 pool38 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool39 : List FTab := [63,4032,520257,2396745,16540038]

set_option maxHeartbeats 0 in
theorem dead39 : fits 4 pool39 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool40 : List FTab := [63,4032,520257,2617929,16540038]

set_option maxHeartbeats 0 in
theorem dead40 : fits 4 pool40 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool41 : List FTab := [63,4032,520257,2663050,16540038]

set_option maxHeartbeats 0 in
theorem dead41 : fits 4 pool41 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool42 : List FTab := [63,4032,520257,3195660,16540038]

set_option maxHeartbeats 0 in
theorem dead42 : fits 4 pool42 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool43 : List FTab := [63,4032,520257,3728270,16540038]

set_option maxHeartbeats 0 in
theorem dead43 : fits 4 pool43 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool44 : List FTab := [63,4032,520257,16540038,16548360]

set_option maxHeartbeats 0 in
theorem dead44 : fits 4 pool44 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool45 : List FTab := [63,4032,520257,16540038,16556682]

set_option maxHeartbeats 0 in
theorem dead45 : fits 4 pool45 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool46 : List FTab := [63,4032,520257,16540038,16565004]

set_option maxHeartbeats 0 in
theorem dead46 : fits 4 pool46 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool47 : List FTab := [63,4032,520257,16540038,16573326]

set_option maxHeartbeats 0 in
theorem dead47 : fits 4 pool47 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool48 : List FTab := [63,4032,520319,2130440,16540038]

set_option maxHeartbeats 0 in
theorem dead48 : fits 4 pool48 = false :=
  replay_node (cs := [pool11,pool14]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead11, dead14])

def pool49 : List FTab := [63,4032,520769,532610,16531716]

set_option maxHeartbeats 0 in
theorem dead49 : fits 4 pool49 = false :=
  replay_node (cs := [pool2]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead2])

def pool50 : List FTab := [63,4032,520769,1065220,16523394]

set_option maxHeartbeats 0 in
theorem dead50 : fits 4 pool50 = false :=
  replay_node (cs := [pool2]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead2])

def pool51 : List FTab := [63,4032,520769,1597830,16515072]

set_option maxHeartbeats 0 in
theorem dead51 : fits 4 pool51 = false :=
  replay_node (cs := [pool2]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead2])

def pool52 : List FTab := [63,4032,532610,1327364,2617929]

set_option maxHeartbeats 0 in
theorem dead52 : fits 4 pool52 = false :=
  replay_node (cs := [pool3]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead3])

def pool53 : List FTab := [63,4032,794754,1065220,2617929]

set_option maxHeartbeats 0 in
theorem dead53 : fits 4 pool53 = false :=
  replay_node (cs := [pool3]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead3])

def pool54 : List FTab := [63,4095,520257,2130440,16540038]

set_option maxHeartbeats 0 in
theorem dead54 : fits 4 pool54 = false :=
  replay_node (cs := [pool12,pool13,pool14]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead12, dead13, dead14])

def pool55 : List FTab := [63,28608,266305,1597830,16548360]

set_option maxHeartbeats 0 in
theorem dead55 : fits 4 pool55 = false :=
  replay_node (cs := [pool4]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead4])

def pool56 : List FTab := [63,28608,266305,2130440,16540038]

set_option maxHeartbeats 0 in
theorem dead56 : fits 4 pool56 = false :=
  replay_node (cs := [pool4]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead4])

def pool57 : List FTab := [63,28608,266305,3728270,16515072]

set_option maxHeartbeats 0 in
theorem dead57 : fits 4 pool57 = false :=
  replay_node (cs := [pool4]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead4])

def pool58 : List FTab := [63,258048,266176,1597830,2396745]

set_option maxHeartbeats 0 in
theorem dead58 : fits 4 pool58 = false :=
  replay_node (cs := [pool5]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead5])

def pool59 : List FTab := [63,266176,266305,1597830,2355720]

set_option maxHeartbeats 0 in
theorem dead59 : fits 4 pool59 = false :=
  replay_node (cs := [pool5]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead5])

def pool60 : List FTab := [63,266176,520257,1597830,2130440]

set_option maxHeartbeats 0 in
theorem dead60 : fits 4 pool60 = false :=
  replay_node (cs := [pool5]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead5])

def pool61 : List FTab := [63,266176,532610,1065220,2617929]

set_option maxHeartbeats 0 in
theorem dead61 : fits 4 pool61 = false :=
  replay_node (cs := [pool5]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead5])

def pool62 : List FTab := [575,4032,258048,266305,16540038]

set_option maxHeartbeats 0 in
theorem dead62 : fits 4 pool62 = false :=
  replay_node (cs := [pool6]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead6])

def pool63 : List FTab := [575,4032,520257,532610,16531716]

set_option maxHeartbeats 0 in
theorem dead63 : fits 4 pool63 = false :=
  replay_node (cs := [pool6]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead6])

def pool64 : List FTab := [575,4032,520257,1065220,16523394]

set_option maxHeartbeats 0 in
theorem dead64 : fits 4 pool64 = false :=
  replay_node (cs := [pool6]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead6])

def pool65 : List FTab := [575,4032,520257,1597830,16515072]

set_option maxHeartbeats 0 in
theorem dead65 : fits 4 pool65 = false :=
  replay_node (cs := [pool6]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead6])

def pool66 : List FTab := [4032,24639,266305,1597830,16548360]

set_option maxHeartbeats 0 in
theorem dead66 : fits 4 pool66 = false :=
  replay_node (cs := [pool7]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead7])

def pool67 : List FTab := [4032,24639,266305,2130440,16540038]

set_option maxHeartbeats 0 in
theorem dead67 : fits 4 pool67 = false :=
  replay_node (cs := [pool7]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead7])

def pool68 : List FTab := [4032,24639,266305,3728270,16515072]

set_option maxHeartbeats 0 in
theorem dead68 : fits 4 pool68 = false :=
  replay_node (cs := [pool7]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead7])

def pool69 : List FTab := [4032,25023,266305,2130440,16515072]

set_option maxHeartbeats 0 in
theorem dead69 : fits 4 pool69 = false :=
  replay_node (cs := [pool8]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead8])

def pool70 : List FTab := [4032,258048,262207,1597830,2396745]

set_option maxHeartbeats 0 in
theorem dead70 : fits 4 pool70 = false :=
  replay_node (cs := [pool9]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead9])

def pool71 : List FTab := [4032,258048,262271,1597830,2130440]

set_option maxHeartbeats 0 in
theorem dead71 : fits 4 pool71 = false :=
  replay_node (cs := [pool10]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead10])

def pool72 : List FTab := [4032,258048,266367,1597830,16548415]

set_option maxHeartbeats 0 in
theorem dead72 : fits 4 pool72 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool73 : List FTab := [4032,258048,266367,1597887,16548360]

set_option maxHeartbeats 0 in
theorem dead73 : fits 4 pool73 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool74 : List FTab := [4032,258048,266367,2130440,16540095]

set_option maxHeartbeats 0 in
theorem dead74 : fits 4 pool74 = false :=
  replay_node (cs := [pool11]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead11])

def pool75 : List FTab := [4032,258048,266367,2130495,16540038]

set_option maxHeartbeats 0 in
theorem dead75 : fits 4 pool75 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool76 : List FTab := [4032,258111,266305,1597887,16548360]

set_option maxHeartbeats 0 in
theorem dead76 : fits 4 pool76 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool77 : List FTab := [4032,258111,266305,2130440,16540095]

set_option maxHeartbeats 0 in
theorem dead77 : fits 4 pool77 = false :=
  replay_node (cs := [pool11]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead11])

def pool78 : List FTab := [4032,262207,266305,1597830,2355720]

set_option maxHeartbeats 0 in
theorem dead78 : fits 4 pool78 = false :=
  replay_node (cs := [pool9]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead9])

def pool79 : List FTab := [4032,262207,520257,1597830,2130440]

set_option maxHeartbeats 0 in
theorem dead79 : fits 4 pool79 = false :=
  replay_node (cs := [pool9]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead9])

def pool80 : List FTab := [4032,262207,532610,1065220,2617929]

set_option maxHeartbeats 0 in
theorem dead80 : fits 4 pool80 = false :=
  replay_node (cs := [pool9]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead9])

def pool81 : List FTab := [4032,262271,532610,1065220,2355720]

set_option maxHeartbeats 0 in
theorem dead81 : fits 4 pool81 = false :=
  replay_node (cs := [pool10]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead10])

def pool82 : List FTab := [4032,266305,1597887,2355775,16515072]

set_option maxHeartbeats 0 in
theorem dead82 : fits 4 pool82 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool83 : List FTab := [4032,266367,1597830,2355720,16515135]

set_option maxHeartbeats 0 in
theorem dead83 : fits 4 pool83 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool84 : List FTab := [4032,266367,1597887,2355720,16515072]

set_option maxHeartbeats 0 in
theorem dead84 : fits 4 pool84 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool85 : List FTab := [4032,520257,532671,2130495,16531716]

set_option maxHeartbeats 0 in
theorem dead85 : fits 4 pool85 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool86 : List FTab := [4032,520257,1065279,2130495,16523394]

set_option maxHeartbeats 0 in
theorem dead86 : fits 4 pool86 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool87 : List FTab := [4032,520257,1597887,2130495,16515072]

set_option maxHeartbeats 0 in
theorem dead87 : fits 4 pool87 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool88 : List FTab := [4032,520319,532610,2130440,16531775]

set_option maxHeartbeats 0 in
theorem dead88 : fits 4 pool88 = false :=
  replay_node (cs := [pool11]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead11])

def pool89 : List FTab := [4032,520319,532671,2130440,16531716]

set_option maxHeartbeats 0 in
theorem dead89 : fits 4 pool89 = false :=
  replay_node (cs := [pool11]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead11])

def pool90 : List FTab := [4032,520319,1065220,2130440,16523455]

set_option maxHeartbeats 0 in
theorem dead90 : fits 4 pool90 = false :=
  replay_node (cs := [pool11]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead11])

def pool91 : List FTab := [4032,520319,1065279,2130440,16523394]

set_option maxHeartbeats 0 in
theorem dead91 : fits 4 pool91 = false :=
  replay_node (cs := [pool11]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead11])

def pool92 : List FTab := [4032,520319,1597830,2130440,16515135]

set_option maxHeartbeats 0 in
theorem dead92 : fits 4 pool92 = false :=
  replay_node (cs := [pool11]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead11])

def pool93 : List FTab := [4032,520319,1597887,2130440,16515072]

set_option maxHeartbeats 0 in
theorem dead93 : fits 4 pool93 = false :=
  replay_node (cs := [pool11]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead11])

def pool94 : List FTab := [4095,258048,266305,1597830,16548415]

set_option maxHeartbeats 0 in
theorem dead94 : fits 4 pool94 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool95 : List FTab := [4095,258048,266305,1597887,16548360]

set_option maxHeartbeats 0 in
theorem dead95 : fits 4 pool95 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool96 : List FTab := [4095,258048,266305,2130440,16540095]

set_option maxHeartbeats 0 in
theorem dead96 : fits 4 pool96 = false :=
  replay_node (cs := [pool12]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead12])

def pool97 : List FTab := [4095,258048,266305,2130495,16540038]

set_option maxHeartbeats 0 in
theorem dead97 : fits 4 pool97 = false :=
  replay_node (cs := [pool13]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead13])

def pool98 : List FTab := [4095,258048,266367,1597830,16548360]

set_option maxHeartbeats 0 in
theorem dead98 : fits 4 pool98 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool99 : List FTab := [4095,258048,266367,2130440,16540038]

set_option maxHeartbeats 0 in
theorem dead99 : fits 4 pool99 = false :=
  replay_node (cs := [pool14]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead14])

def pool100 : List FTab := [4095,258111,266305,1597830,16548360]

set_option maxHeartbeats 0 in
theorem dead100 : fits 4 pool100 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool101 : List FTab := [4095,258111,266305,2130440,16540038]

set_option maxHeartbeats 0 in
theorem dead101 : fits 4 pool101 = false :=
  replay_node (cs := [pool14]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead14])

def pool102 : List FTab := [4095,266305,1597830,2355720,16515135]

set_option maxHeartbeats 0 in
theorem dead102 : fits 4 pool102 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool103 : List FTab := [4095,266305,1597830,2355775,16515072]

set_option maxHeartbeats 0 in
theorem dead103 : fits 4 pool103 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool104 : List FTab := [4095,266305,1597887,2355720,16515072]

set_option maxHeartbeats 0 in
theorem dead104 : fits 4 pool104 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool105 : List FTab := [4095,266367,1597830,2355720,16515072]

set_option maxHeartbeats 0 in
theorem dead105 : fits 4 pool105 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool106 : List FTab := [4095,520257,532610,2130440,16531775]

set_option maxHeartbeats 0 in
theorem dead106 : fits 4 pool106 = false :=
  replay_node (cs := [pool12]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead12])

def pool107 : List FTab := [4095,520257,532610,2130495,16531716]

set_option maxHeartbeats 0 in
theorem dead107 : fits 4 pool107 = false :=
  replay_node (cs := [pool13]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead13])

def pool108 : List FTab := [4095,520257,532671,2130440,16531716]

set_option maxHeartbeats 0 in
theorem dead108 : fits 4 pool108 = false :=
  replay_node (cs := [pool12]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead12])

def pool109 : List FTab := [4095,520257,1065220,2130440,16523455]

set_option maxHeartbeats 0 in
theorem dead109 : fits 4 pool109 = false :=
  replay_node (cs := [pool12]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead12])

def pool110 : List FTab := [4095,520257,1065220,2130495,16523394]

set_option maxHeartbeats 0 in
theorem dead110 : fits 4 pool110 = false :=
  replay_node (cs := [pool13]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead13])

def pool111 : List FTab := [4095,520257,1065279,2130440,16523394]

set_option maxHeartbeats 0 in
theorem dead111 : fits 4 pool111 = false :=
  replay_node (cs := [pool12]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead12])

def pool112 : List FTab := [4095,520257,1597830,2130440,16515135]

set_option maxHeartbeats 0 in
theorem dead112 : fits 4 pool112 = false :=
  replay_node (cs := [pool12]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead12])

def pool113 : List FTab := [4095,520257,1597830,2130495,16515072]

set_option maxHeartbeats 0 in
theorem dead113 : fits 4 pool113 = false :=
  replay_node (cs := [pool13]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead13])

def pool114 : List FTab := [4095,520257,1597887,2130440,16515072]

set_option maxHeartbeats 0 in
theorem dead114 : fits 4 pool114 = false :=
  replay_node (cs := [pool12]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead12])

def pool115 : List FTab := [4095,520319,532610,2130440,16531716]

set_option maxHeartbeats 0 in
theorem dead115 : fits 4 pool115 = false :=
  replay_node (cs := [pool14]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead14])

def pool116 : List FTab := [4095,520319,1065220,2130440,16523394]

set_option maxHeartbeats 0 in
theorem dead116 : fits 4 pool116 = false :=
  replay_node (cs := [pool14]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead14])

def pool117 : List FTab := [4095,520319,1597830,2130440,16515072]

set_option maxHeartbeats 0 in
theorem dead117 : fits 4 pool117 = false :=
  replay_node (cs := [pool14]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead14])

def pool118 : List FTab := [0,63,4032,520257,2130440,16540038]

set_option maxHeartbeats 0 in
theorem dead118 : fits 5 pool118 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool119 : List FTab := [63,512,4032,258048,266305,16540038]

set_option maxHeartbeats 0 in
theorem dead119 : fits 5 pool119 = false :=
  replay_node (cs := [pool15,pool18,pool19,pool21,pool62]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead15, dead18, dead19, dead21, dead62])

def pool120 : List FTab := [63,512,4032,520257,532610,16531716]

set_option maxHeartbeats 0 in
theorem dead120 : fits 5 pool120 = false :=
  replay_node (cs := [pool15,pool28,pool29,pool49,pool63]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead15, dead28, dead29, dead49, dead63])

def pool121 : List FTab := [63,512,4032,520257,1065220,16523394]

set_option maxHeartbeats 0 in
theorem dead121 : fits 5 pool121 = false :=
  replay_node (cs := [pool15,pool30,pool31,pool50,pool64]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead15, dead30, dead31, dead50, dead64])

def pool122 : List FTab := [63,512,4032,520257,1597830,16515072]

set_option maxHeartbeats 0 in
theorem dead122 : fits 5 pool122 = false :=
  replay_node (cs := [pool15,pool32,pool33,pool51,pool65]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead15, dead32, dead33, dead51, dead65])

def pool123 : List FTab := [63,4032,24576,266305,1597830,16548360]

set_option maxHeartbeats 0 in
theorem dead123 : fits 5 pool123 = false :=
  replay_node (cs := [pool16,pool25,pool55,pool66]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead16, dead25, dead55, dead66])

def pool124 : List FTab := [63,4032,24576,266305,2130440,16540038]

set_option maxHeartbeats 0 in
theorem dead124 : fits 5 pool124 = false :=
  replay_node (cs := [pool16,pool26,pool56,pool67]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead16, dead26, dead56, dead67])

def pool125 : List FTab := [63,4032,24576,266305,3728270,16515072]

set_option maxHeartbeats 0 in
theorem dead125 : fits 5 pool125 = false :=
  replay_node (cs := [pool16,pool27,pool57,pool68]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead16, dead27, dead57, dead68])

def pool126 : List FTab := [63,4032,24960,266305,2130440,16515072]

set_option maxHeartbeats 0 in
theorem dead126 : fits 5 pool126 = false :=
  replay_node (cs := [pool17,pool69]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead17, dead69])

def pool127 : List FTab := [63,4032,258048,262144,1597830,2396745]

set_option maxHeartbeats 0 in
theorem dead127 : fits 5 pool127 = false :=
  replay_node (cs := [pool20,pool22,pool58,pool70]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead20, dead22, dead58, dead70])

def pool128 : List FTab := [63,4032,258048,262208,1597830,2130440]

set_option maxHeartbeats 0 in
theorem dead128 : fits 5 pool128 = false :=
  replay_node (cs := [pool23,pool71]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead23, dead71])

def pool129 : List FTab := [63,4032,258048,266305,532610,16532228]

set_option maxHeartbeats 0 in
theorem dead129 : fits 5 pool129 = false :=
  replay_node (cs := [pool18,pool28]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead18, dead28])

def pool130 : List FTab := [63,4032,258048,266305,533122,16531716]

set_option maxHeartbeats 0 in
theorem dead130 : fits 5 pool130 = false :=
  replay_node (cs := [pool18,pool29]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead18, dead29])

def pool131 : List FTab := [63,4032,258048,266305,1065220,16523906]

set_option maxHeartbeats 0 in
theorem dead131 : fits 5 pool131 = false :=
  replay_node (cs := [pool18,pool30]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead18, dead30])

def pool132 : List FTab := [63,4032,258048,266305,1065732,16523394]

set_option maxHeartbeats 0 in
theorem dead132 : fits 5 pool132 = false :=
  replay_node (cs := [pool18,pool31]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead18, dead31])

def pool133 : List FTab := [63,4032,258048,266305,1597830,2392584]

set_option maxHeartbeats 0 in
theorem dead133 : fits 5 pool133 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool134 : List FTab := [63,4032,258048,266305,1597830,16515584]

set_option maxHeartbeats 0 in
theorem dead134 : fits 5 pool134 = false :=
  replay_node (cs := [pool18,pool32]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead18, dead32])

def pool135 : List FTab := [63,4032,258048,266305,1597830,16548415]

set_option maxHeartbeats 0 in
theorem dead135 : fits 5 pool135 = false :=
  replay_node (cs := [pool72,pool94]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead72, dead94])

def pool136 : List FTab := [63,4032,258048,266305,1597830,16556682]

set_option maxHeartbeats 0 in
theorem dead136 : fits 5 pool136 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool137 : List FTab := [63,4032,258048,266305,1597830,16565004]

set_option maxHeartbeats 0 in
theorem dead137 : fits 5 pool137 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool138 : List FTab := [63,4032,258048,266305,1597830,16573326]

set_option maxHeartbeats 0 in
theorem dead138 : fits 5 pool138 = false :=
  replay_node (cs := [pool16]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead16])

def pool139 : List FTab := [63,4032,258048,266305,1597887,16548360]

set_option maxHeartbeats 0 in
theorem dead139 : fits 5 pool139 = false :=
  replay_node (cs := [pool73,pool76,pool95]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead73, dead76, dead95])

def pool140 : List FTab := [63,4032,258048,266305,1598342,16515072]

set_option maxHeartbeats 0 in
theorem dead140 : fits 5 pool140 = false :=
  replay_node (cs := [pool18,pool33]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead18, dead33])

def pool141 : List FTab := [63,4032,258048,266305,1859974,2130440]

set_option maxHeartbeats 0 in
theorem dead141 : fits 5 pool141 = false :=
  replay_node (cs := [pool20,pool24,pool34]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead20, dead24, dead34])

def pool142 : List FTab := [63,4032,258048,266305,2130440,16540038]

set_option maxHeartbeats 0 in
theorem dead142 : fits 5 pool142 = false :=
  replay_node (cs := [pool35]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead35])

def pool143 : List FTab := [63,4032,258048,266305,2130440,16540095]

set_option maxHeartbeats 0 in
theorem dead143 : fits 5 pool143 = false :=
  replay_node (cs := [pool36,pool74,pool77,pool96]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead36, dead74, dead77, dead96])

def pool144 : List FTab := [63,4032,258048,266305,2130495,16540038]

set_option maxHeartbeats 0 in
theorem dead144 : fits 5 pool144 = false :=
  replay_node (cs := [pool37,pool75,pool97]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead37, dead75, dead97])

def pool145 : List FTab := [63,4032,258048,266305,2355720,16540038]

set_option maxHeartbeats 0 in
theorem dead145 : fits 5 pool145 = false :=
  replay_node (cs := [pool38]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead38])

def pool146 : List FTab := [63,4032,258048,266305,2396745,16540038]

set_option maxHeartbeats 0 in
theorem dead146 : fits 5 pool146 = false :=
  replay_node (cs := [pool39]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead39])

def pool147 : List FTab := [63,4032,258048,266305,2663050,16540038]

set_option maxHeartbeats 0 in
theorem dead147 : fits 5 pool147 = false :=
  replay_node (cs := [pool41]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead41])

def pool148 : List FTab := [63,4032,258048,266305,3195660,16540038]

set_option maxHeartbeats 0 in
theorem dead148 : fits 5 pool148 = false :=
  replay_node (cs := [pool42]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead42])

def pool149 : List FTab := [63,4032,258048,266305,3728270,16540038]

set_option maxHeartbeats 0 in
theorem dead149 : fits 5 pool149 = false :=
  replay_node (cs := [pool43]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead43])

def pool150 : List FTab := [63,4032,258048,266305,16540038,16548360]

set_option maxHeartbeats 0 in
theorem dead150 : fits 5 pool150 = false :=
  replay_node (cs := [pool44]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead44])

def pool151 : List FTab := [63,4032,258048,266305,16540038,16556682]

set_option maxHeartbeats 0 in
theorem dead151 : fits 5 pool151 = false :=
  replay_node (cs := [pool45]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead45])

def pool152 : List FTab := [63,4032,258048,266305,16540038,16565004]

set_option maxHeartbeats 0 in
theorem dead152 : fits 5 pool152 = false :=
  replay_node (cs := [pool46]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead46])

def pool153 : List FTab := [63,4032,258048,266305,16540038,16573326]

set_option maxHeartbeats 0 in
theorem dead153 : fits 5 pool153 = false :=
  replay_node (cs := [pool16,pool47]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead16, dead47])

def pool154 : List FTab := [63,4032,258048,266367,1597830,16548360]

set_option maxHeartbeats 0 in
theorem dead154 : fits 5 pool154 = false :=
  replay_node (cs := [pool72,pool73,pool98]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead72, dead73, dead98])

def pool155 : List FTab := [63,4032,258048,266367,2130440,16540038]

set_option maxHeartbeats 0 in
theorem dead155 : fits 5 pool155 = false :=
  replay_node (cs := [pool48,pool74,pool75,pool99]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead48, dead74, dead75, dead99])

def pool156 : List FTab := [63,4032,258048,266817,532610,16531716]

set_option maxHeartbeats 0 in
theorem dead156 : fits 5 pool156 = false :=
  replay_node (cs := [pool19,pool49]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead19, dead49])

def pool157 : List FTab := [63,4032,258048,266817,1065220,16523394]

set_option maxHeartbeats 0 in
theorem dead157 : fits 5 pool157 = false :=
  replay_node (cs := [pool19,pool50]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead19, dead50])

def pool158 : List FTab := [63,4032,258048,266817,1597830,16515072]

set_option maxHeartbeats 0 in
theorem dead158 : fits 5 pool158 = false :=
  replay_node (cs := [pool19,pool51]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead19, dead51])

def pool159 : List FTab := [63,4032,258048,520257,2130440,16540038]

set_option maxHeartbeats 0 in
theorem dead159 : fits 5 pool159 = false :=
  replay_node (cs := [pool38]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead38])

def pool160 : List FTab := [63,4032,258048,532610,1327364,2396745]

set_option maxHeartbeats 0 in
theorem dead160 : fits 5 pool160 = false :=
  replay_node (cs := [pool20,pool52]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead20, dead52])

def pool161 : List FTab := [63,4032,258048,794754,1065220,2396745]

set_option maxHeartbeats 0 in
theorem dead161 : fits 5 pool161 = false :=
  replay_node (cs := [pool20,pool53]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead20, dead53])

def pool162 : List FTab := [63,4032,258111,266305,1597830,16548360]

set_option maxHeartbeats 0 in
theorem dead162 : fits 5 pool162 = false :=
  replay_node (cs := [pool76,pool100]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead76, dead100])

def pool163 : List FTab := [63,4032,258111,266305,2130440,16540038]

set_option maxHeartbeats 0 in
theorem dead163 : fits 5 pool163 = false :=
  replay_node (cs := [pool48,pool77,pool101]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead48, dead77, dead101])

def pool164 : List FTab := [63,4032,258560,266305,532610,16531716]

set_option maxHeartbeats 0 in
theorem dead164 : fits 5 pool164 = false :=
  replay_node (cs := [pool21,pool49]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead21, dead49])

def pool165 : List FTab := [63,4032,258560,266305,1065220,16523394]

set_option maxHeartbeats 0 in
theorem dead165 : fits 5 pool165 = false :=
  replay_node (cs := [pool21,pool50]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead21, dead50])

def pool166 : List FTab := [63,4032,258560,266305,1597830,16515072]

set_option maxHeartbeats 0 in
theorem dead166 : fits 5 pool166 = false :=
  replay_node (cs := [pool21,pool51]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead21, dead51])

def pool167 : List FTab := [63,4032,262080,266305,1597830,16548360]

set_option maxHeartbeats 0 in
theorem dead167 : fits 5 pool167 = false :=
  replay_node (cs := [pool17]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead17])

def pool168 : List FTab := [63,4032,262080,266305,2130440,16540038]

set_option maxHeartbeats 0 in
theorem dead168 : fits 5 pool168 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool169 : List FTab := [63,4032,262144,266305,1597830,2355720]

set_option maxHeartbeats 0 in
theorem dead169 : fits 5 pool169 = false :=
  replay_node (cs := [pool22,pool24,pool59,pool78]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead22, dead24, dead59, dead78])

def pool170 : List FTab := [63,4032,262144,520257,1597830,2130440]

set_option maxHeartbeats 0 in
theorem dead170 : fits 5 pool170 = false :=
  replay_node (cs := [pool22,pool34,pool60,pool79]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead22, dead34, dead60, dead79])

def pool171 : List FTab := [63,4032,262144,532610,1065220,2617929]

set_option maxHeartbeats 0 in
theorem dead171 : fits 5 pool171 = false :=
  replay_node (cs := [pool22,pool52,pool53,pool61,pool80]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead22, dead52, dead53, dead61, dead80])

def pool172 : List FTab := [63,4032,262208,532610,1065220,2355720]

set_option maxHeartbeats 0 in
theorem dead172 : fits 5 pool172 = false :=
  replay_node (cs := [pool23,pool81]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead23, dead81])

def pool173 : List FTab := [63,4032,266305,520257,1597830,16548360]

set_option maxHeartbeats 0 in
theorem dead173 : fits 5 pool173 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool174 : List FTab := [63,4032,266305,520257,2130440,16540038]

set_option maxHeartbeats 0 in
theorem dead174 : fits 5 pool174 = false :=
  replay_node (cs := [pool39]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead39])

def pool175 : List FTab := [63,4032,266305,532610,1327364,2355720]

set_option maxHeartbeats 0 in
theorem dead175 : fits 5 pool175 = false :=
  replay_node (cs := [pool24,pool52]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead24, dead52])

def pool176 : List FTab := [63,4032,266305,794754,1065220,2355720]

set_option maxHeartbeats 0 in
theorem dead176 : fits 5 pool176 = false :=
  replay_node (cs := [pool24,pool53]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead24, dead53])

def pool177 : List FTab := [63,4032,266305,1597830,2155016,16515072]

set_option maxHeartbeats 0 in
theorem dead177 : fits 5 pool177 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool178 : List FTab := [63,4032,266305,1597830,2355720,16515135]

set_option maxHeartbeats 0 in
theorem dead178 : fits 5 pool178 = false :=
  replay_node (cs := [pool83,pool102]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead83, dead102])

def pool179 : List FTab := [63,4032,266305,1597830,2355720,16519104]

set_option maxHeartbeats 0 in
theorem dead179 : fits 5 pool179 = false :=
  replay_node (cs := [pool23]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead23])

def pool180 : List FTab := [63,4032,266305,1597830,2355720,16523394]

set_option maxHeartbeats 0 in
theorem dead180 : fits 5 pool180 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool181 : List FTab := [63,4032,266305,1597830,2355720,16531716]

set_option maxHeartbeats 0 in
theorem dead181 : fits 5 pool181 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool182 : List FTab := [63,4032,266305,1597830,2355720,16540038]

set_option maxHeartbeats 0 in
theorem dead182 : fits 5 pool182 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool183 : List FTab := [63,4032,266305,1597830,2355720,16548360]

set_option maxHeartbeats 0 in
theorem dead183 : fits 5 pool183 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool184 : List FTab := [63,4032,266305,1597830,2355720,16581648]

set_option maxHeartbeats 0 in
theorem dead184 : fits 5 pool184 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool185 : List FTab := [63,4032,266305,1597830,2355720,16648224]

set_option maxHeartbeats 0 in
theorem dead185 : fits 5 pool185 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool186 : List FTab := [63,4032,266305,1597830,2355775,16515072]

set_option maxHeartbeats 0 in
theorem dead186 : fits 5 pool186 = false :=
  replay_node (cs := [pool82,pool103]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead82, dead103])

def pool187 : List FTab := [63,4032,266305,1597830,2617929,16515072]

set_option maxHeartbeats 0 in
theorem dead187 : fits 5 pool187 = false :=
  replay_node (cs := [pool22]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead22])

def pool188 : List FTab := [63,4032,266305,1597830,4453392,16548360]

set_option maxHeartbeats 0 in
theorem dead188 : fits 5 pool188 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool189 : List FTab := [63,4032,266305,1597830,8648736,16548360]

set_option maxHeartbeats 0 in
theorem dead189 : fits 5 pool189 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool190 : List FTab := [63,4032,266305,1597887,2355720,16515072]

set_option maxHeartbeats 0 in
theorem dead190 : fits 5 pool190 = false :=
  replay_node (cs := [pool82,pool84,pool104]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead82, dead84, dead104])

def pool191 : List FTab := [63,4032,266367,1597830,2355720,16515072]

set_option maxHeartbeats 0 in
theorem dead191 : fits 5 pool191 = false :=
  replay_node (cs := [pool83,pool84,pool105]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead83, dead84, dead105])

def pool192 : List FTab := [63,4032,290881,1597830,2130440,16515072]

set_option maxHeartbeats 0 in
theorem dead192 : fits 5 pool192 = false :=
  replay_node (cs := [pool25,pool26,pool27]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead25, dead26, dead27])

def pool193 : List FTab := [63,4032,520257,532610,1065220,16515584]

set_option maxHeartbeats 0 in
theorem dead193 : fits 5 pool193 = false :=
  replay_node (cs := [pool28,pool30,pool32]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead28, dead30, dead32])

def pool194 : List FTab := [63,4032,520257,532610,1065732,16515072]

set_option maxHeartbeats 0 in
theorem dead194 : fits 5 pool194 = false :=
  replay_node (cs := [pool28,pool31,pool33]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead28, dead31, dead33])

def pool195 : List FTab := [63,4032,520257,532610,1327364,2130440]

set_option maxHeartbeats 0 in
theorem dead195 : fits 5 pool195 = false :=
  replay_node (cs := [pool34,pool52]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead34, dead52])

def pool196 : List FTab := [63,4032,520257,532610,2130440,16531775]

set_option maxHeartbeats 0 in
theorem dead196 : fits 5 pool196 = false :=
  replay_node (cs := [pool36,pool88,pool106]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead36, dead88, dead106])

def pool197 : List FTab := [63,4032,520257,532610,2130440,16540038]

set_option maxHeartbeats 0 in
theorem dead197 : fits 5 pool197 = false :=
  replay_node (cs := [pool41]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead41])

def pool198 : List FTab := [63,4032,520257,532610,2130495,16531716]

set_option maxHeartbeats 0 in
theorem dead198 : fits 5 pool198 = false :=
  replay_node (cs := [pool37,pool85,pool107]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead37, dead85, dead107])

def pool199 : List FTab := [63,4032,520257,532610,2355720,16531716]

set_option maxHeartbeats 0 in
theorem dead199 : fits 5 pool199 = false :=
  replay_node (cs := [pool38]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead38])

def pool200 : List FTab := [63,4032,520257,532610,2396745,16531716]

set_option maxHeartbeats 0 in
theorem dead200 : fits 5 pool200 = false :=
  replay_node (cs := [pool39]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead39])

def pool201 : List FTab := [63,4032,520257,532610,2617929,16531716]

set_option maxHeartbeats 0 in
theorem dead201 : fits 5 pool201 = false :=
  replay_node (cs := [pool40]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead40])

def pool202 : List FTab := [63,4032,520257,532610,2663050,16531716]

set_option maxHeartbeats 0 in
theorem dead202 : fits 5 pool202 = false :=
  replay_node (cs := [pool41]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead41])

def pool203 : List FTab := [63,4032,520257,532610,3195660,16531716]

set_option maxHeartbeats 0 in
theorem dead203 : fits 5 pool203 = false :=
  replay_node (cs := [pool42]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead42])

def pool204 : List FTab := [63,4032,520257,532610,16531716,16548360]

set_option maxHeartbeats 0 in
theorem dead204 : fits 5 pool204 = false :=
  replay_node (cs := [pool44]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead44])

def pool205 : List FTab := [63,4032,520257,532610,16531716,16565004]

set_option maxHeartbeats 0 in
theorem dead205 : fits 5 pool205 = false :=
  replay_node (cs := [pool46]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead46])

def pool206 : List FTab := [63,4032,520257,532671,2130440,16531716]

set_option maxHeartbeats 0 in
theorem dead206 : fits 5 pool206 = false :=
  replay_node (cs := [pool36,pool85,pool89,pool108]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead36, dead85, dead89, dead108])

def pool207 : List FTab := [63,4032,520257,533122,1065220,16515072]

set_option maxHeartbeats 0 in
theorem dead207 : fits 5 pool207 = false :=
  replay_node (cs := [pool29,pool30,pool33]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead29, dead30, dead33])

def pool208 : List FTab := [63,4032,520257,794754,1065220,2130440]

set_option maxHeartbeats 0 in
theorem dead208 : fits 5 pool208 = false :=
  replay_node (cs := [pool34,pool53]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead34, dead53])

def pool209 : List FTab := [63,4032,520257,1065220,2130440,16523455]

set_option maxHeartbeats 0 in
theorem dead209 : fits 5 pool209 = false :=
  replay_node (cs := [pool36,pool90,pool109]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead36, dead90, dead109])

def pool210 : List FTab := [63,4032,520257,1065220,2130440,16540038]

set_option maxHeartbeats 0 in
theorem dead210 : fits 5 pool210 = false :=
  replay_node (cs := [pool42]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead42])

def pool211 : List FTab := [63,4032,520257,1065220,2130495,16523394]

set_option maxHeartbeats 0 in
theorem dead211 : fits 5 pool211 = false :=
  replay_node (cs := [pool37,pool86,pool110]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead37, dead86, dead110])

def pool212 : List FTab := [63,4032,520257,1065220,2355720,16523394]

set_option maxHeartbeats 0 in
theorem dead212 : fits 5 pool212 = false :=
  replay_node (cs := [pool38]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead38])

def pool213 : List FTab := [63,4032,520257,1065220,2396745,16523394]

set_option maxHeartbeats 0 in
theorem dead213 : fits 5 pool213 = false :=
  replay_node (cs := [pool39]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead39])

def pool214 : List FTab := [63,4032,520257,1065220,2617929,16523394]

set_option maxHeartbeats 0 in
theorem dead214 : fits 5 pool214 = false :=
  replay_node (cs := [pool40]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead40])

def pool215 : List FTab := [63,4032,520257,1065220,2663050,16523394]

set_option maxHeartbeats 0 in
theorem dead215 : fits 5 pool215 = false :=
  replay_node (cs := [pool41]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead41])

def pool216 : List FTab := [63,4032,520257,1065220,3195660,16523394]

set_option maxHeartbeats 0 in
theorem dead216 : fits 5 pool216 = false :=
  replay_node (cs := [pool42]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead42])

def pool217 : List FTab := [63,4032,520257,1065220,16523394,16548360]

set_option maxHeartbeats 0 in
theorem dead217 : fits 5 pool217 = false :=
  replay_node (cs := [pool44]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead44])

def pool218 : List FTab := [63,4032,520257,1065220,16523394,16556682]

set_option maxHeartbeats 0 in
theorem dead218 : fits 5 pool218 = false :=
  replay_node (cs := [pool45]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead45])

def pool219 : List FTab := [63,4032,520257,1065279,2130440,16523394]

set_option maxHeartbeats 0 in
theorem dead219 : fits 5 pool219 = false :=
  replay_node (cs := [pool36,pool86,pool91,pool111]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead36, dead86, dead91, dead111])

def pool220 : List FTab := [63,4032,520257,1597830,2130440,16515135]

set_option maxHeartbeats 0 in
theorem dead220 : fits 5 pool220 = false :=
  replay_node (cs := [pool36,pool92,pool112]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead36, dead92, dead112])

def pool221 : List FTab := [63,4032,520257,1597830,2130440,16519104]

set_option maxHeartbeats 0 in
theorem dead221 : fits 5 pool221 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool222 : List FTab := [63,4032,520257,1597830,2130440,16523394]

set_option maxHeartbeats 0 in
theorem dead222 : fits 5 pool222 = false :=
  replay_node (cs := [pool35]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead35])

def pool223 : List FTab := [63,4032,520257,1597830,2130440,16531716]

set_option maxHeartbeats 0 in
theorem dead223 : fits 5 pool223 = false :=
  replay_node (cs := [pool35]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead35])

def pool224 : List FTab := [63,4032,520257,1597830,2130440,16540038]

set_option maxHeartbeats 0 in
theorem dead224 : fits 5 pool224 = false :=
  replay_node (cs := [pool43]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead43])

def pool225 : List FTab := [63,4032,520257,1597830,2130495,16515072]

set_option maxHeartbeats 0 in
theorem dead225 : fits 5 pool225 = false :=
  replay_node (cs := [pool37,pool87,pool113]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead37, dead87, dead113])

def pool226 : List FTab := [63,4032,520257,1597830,2355720,16515072]

set_option maxHeartbeats 0 in
theorem dead226 : fits 5 pool226 = false :=
  replay_node (cs := [pool38]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead38])

def pool227 : List FTab := [63,4032,520257,1597830,2396745,16515072]

set_option maxHeartbeats 0 in
theorem dead227 : fits 5 pool227 = false :=
  replay_node (cs := [pool39]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead39])

def pool228 : List FTab := [63,4032,520257,1597830,2617929,16515072]

set_option maxHeartbeats 0 in
theorem dead228 : fits 5 pool228 = false :=
  replay_node (cs := [pool22,pool40]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead22, dead40])

def pool229 : List FTab := [63,4032,520257,1597830,2663050,16515072]

set_option maxHeartbeats 0 in
theorem dead229 : fits 5 pool229 = false :=
  replay_node (cs := [pool41]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead41])

def pool230 : List FTab := [63,4032,520257,1597830,3195660,16515072]

set_option maxHeartbeats 0 in
theorem dead230 : fits 5 pool230 = false :=
  replay_node (cs := [pool42]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead42])

def pool231 : List FTab := [63,4032,520257,1597830,3728270,16515072]

set_option maxHeartbeats 0 in
theorem dead231 : fits 5 pool231 = false :=
  replay_node (cs := [pool43]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead43])

def pool232 : List FTab := [63,4032,520257,1597830,16515072,16548360]

set_option maxHeartbeats 0 in
theorem dead232 : fits 5 pool232 = false :=
  replay_node (cs := [pool44]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead44])

def pool233 : List FTab := [63,4032,520257,1597887,2130440,16515072]

set_option maxHeartbeats 0 in
theorem dead233 : fits 5 pool233 = false :=
  replay_node (cs := [pool36,pool87,pool93,pool114]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead36, dead87, dead93, dead114])

def pool234 : List FTab := [63,4032,520257,2130440,4260880,16540038]

set_option maxHeartbeats 0 in
theorem dead234 : fits 5 pool234 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool235 : List FTab := [63,4032,520257,2130440,8521760,16540038]

set_option maxHeartbeats 0 in
theorem dead235 : fits 5 pool235 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool236 : List FTab := [63,4032,520257,2130440,16515072,16540038]

set_option maxHeartbeats 0 in
theorem dead236 : fits 5 pool236 = false :=
  replay_node (cs := [pool44]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead44])

def pool237 : List FTab := [63,4032,520257,2130440,16523394,16531716]

set_option maxHeartbeats 0 in
theorem dead237 : fits 5 pool237 = false :=
  replay_node (cs := [pool35]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead35])

def pool238 : List FTab := [63,4032,520257,2130440,16523394,16540038]

set_option maxHeartbeats 0 in
theorem dead238 : fits 5 pool238 = false :=
  replay_node (cs := [pool45]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead45])

def pool239 : List FTab := [63,4032,520257,2130440,16531716,16540038]

set_option maxHeartbeats 0 in
theorem dead239 : fits 5 pool239 = false :=
  replay_node (cs := [pool46]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead46])

def pool240 : List FTab := [63,4032,520257,2130440,16540038]

set_option maxHeartbeats 0 in
theorem dead240 : fits 5 pool240 = false :=
  replay_node (cs := [pool15,pool36,pool37,pool40,pool47,pool48,pool54]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead15, dead36, dead37, dead40, dead47, dead48, dead54])

def pool241 : List FTab := [63,4032,520257,2130440,16540038,16777215]

set_option maxHeartbeats 0 in
theorem dead241 : fits 5 pool241 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool242 : List FTab := [63,4032,520319,532610,2130440,16531716]

set_option maxHeartbeats 0 in
theorem dead242 : fits 5 pool242 = false :=
  replay_node (cs := [pool48,pool88,pool89,pool115]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead48, dead88, dead89, dead115])

def pool243 : List FTab := [63,4032,520319,1065220,2130440,16523394]

set_option maxHeartbeats 0 in
theorem dead243 : fits 5 pool243 = false :=
  replay_node (cs := [pool48,pool90,pool91,pool116]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead48, dead90, dead91, dead116])

def pool244 : List FTab := [63,4032,520319,1597830,2130440,16515072]

set_option maxHeartbeats 0 in
theorem dead244 : fits 5 pool244 = false :=
  replay_node (cs := [pool48,pool92,pool93,pool117]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead48, dead92, dead93, dead117])

def pool245 : List FTab := [63,4032,520769,532610,1065220,16515072]

set_option maxHeartbeats 0 in
theorem dead245 : fits 5 pool245 = false :=
  replay_node (cs := [pool49,pool50,pool51]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead49, dead50, dead51])

def pool246 : List FTab := [63,4095,258048,266305,1597830,16548360]

set_option maxHeartbeats 0 in
theorem dead246 : fits 5 pool246 = false :=
  replay_node (cs := [pool94,pool95,pool98,pool100]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead94, dead95, dead98, dead100])

def pool247 : List FTab := [63,4095,258048,266305,2130440,16540038]

set_option maxHeartbeats 0 in
theorem dead247 : fits 5 pool247 = false :=
  replay_node (cs := [pool54,pool96,pool97,pool99,pool101]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead54, dead96, dead97, dead99, dead101])

def pool248 : List FTab := [63,4095,266305,1597830,2355720,16515072]

set_option maxHeartbeats 0 in
theorem dead248 : fits 5 pool248 = false :=
  replay_node (cs := [pool102,pool103,pool104,pool105]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead102, dead103, dead104, dead105])

def pool249 : List FTab := [63,4095,520257,532610,2130440,16531716]

set_option maxHeartbeats 0 in
theorem dead249 : fits 5 pool249 = false :=
  replay_node (cs := [pool54,pool106,pool107,pool108,pool115]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead54, dead106, dead107, dead108, dead115])

def pool250 : List FTab := [63,4095,520257,1065220,2130440,16523394]

set_option maxHeartbeats 0 in
theorem dead250 : fits 5 pool250 = false :=
  replay_node (cs := [pool54,pool109,pool110,pool111,pool116]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead54, dead109, dead110, dead111, dead116])

def pool251 : List FTab := [63,4095,520257,1597830,2130440,16515072]

set_option maxHeartbeats 0 in
theorem dead251 : fits 5 pool251 = false :=
  replay_node (cs := [pool54,pool112,pool113,pool114,pool117]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead54, dead112, dead113, dead114, dead117])

def pool252 : List FTab := [63,28608,266305,1597830,2130440,16515072]

set_option maxHeartbeats 0 in
theorem dead252 : fits 5 pool252 = false :=
  replay_node (cs := [pool55,pool56,pool57]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead55, dead56, dead57])

def pool253 : List FTab := [63,258048,266176,266305,1597830,2130440]

set_option maxHeartbeats 0 in
theorem dead253 : fits 5 pool253 = false :=
  replay_node (cs := [pool58,pool59,pool60]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead58, dead59, dead60])

def pool254 : List FTab := [63,258048,266176,532610,1065220,2396745]

set_option maxHeartbeats 0 in
theorem dead254 : fits 5 pool254 = false :=
  replay_node (cs := [pool58,pool61]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead58, dead61])

def pool255 : List FTab := [63,262080,266305,1597830,2130440,16519104]

set_option maxHeartbeats 0 in
theorem dead255 : fits 5 pool255 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool256 : List FTab := [63,266176,266305,532610,1065220,2355720]

set_option maxHeartbeats 0 in
theorem dead256 : fits 5 pool256 = false :=
  replay_node (cs := [pool59,pool61]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead59, dead61])

def pool257 : List FTab := [63,266176,520257,532610,1065220,2130440]

set_option maxHeartbeats 0 in
theorem dead257 : fits 5 pool257 = false :=
  replay_node (cs := [pool60,pool61]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead60, dead61])

def pool258 : List FTab := [575,4032,258048,266305,532610,16531716]

set_option maxHeartbeats 0 in
theorem dead258 : fits 5 pool258 = false :=
  replay_node (cs := [pool62,pool63]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead62, dead63])

def pool259 : List FTab := [575,4032,258048,266305,1065220,16523394]

set_option maxHeartbeats 0 in
theorem dead259 : fits 5 pool259 = false :=
  replay_node (cs := [pool62,pool64]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead62, dead64])

def pool260 : List FTab := [575,4032,258048,266305,1597830,16515072]

set_option maxHeartbeats 0 in
theorem dead260 : fits 5 pool260 = false :=
  replay_node (cs := [pool62,pool65]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead62, dead65])

def pool261 : List FTab := [575,4032,520257,532610,1065220,16515072]

set_option maxHeartbeats 0 in
theorem dead261 : fits 5 pool261 = false :=
  replay_node (cs := [pool63,pool64,pool65]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead63, dead64, dead65])

def pool262 : List FTab := [4032,24639,266305,1597830,2130440,16515072]

set_option maxHeartbeats 0 in
theorem dead262 : fits 5 pool262 = false :=
  replay_node (cs := [pool66,pool67,pool68]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead66, dead67, dead68])

def pool263 : List FTab := [4032,258048,262207,266305,1597830,2130440]

set_option maxHeartbeats 0 in
theorem dead263 : fits 5 pool263 = false :=
  replay_node (cs := [pool70,pool78,pool79]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead70, dead78, dead79])

def pool264 : List FTab := [4032,258048,262207,532610,1065220,2396745]

set_option maxHeartbeats 0 in
theorem dead264 : fits 5 pool264 = false :=
  replay_node (cs := [pool70,pool80]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead70, dead80])

def pool265 : List FTab := [4032,258048,262271,532610,1065220,2130440]

set_option maxHeartbeats 0 in
theorem dead265 : fits 5 pool265 = false :=
  replay_node (cs := [pool71,pool81]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead71, dead81])

def pool266 : List FTab := [4032,258048,266305,532671,1065279,16548360]

set_option maxHeartbeats 0 in
theorem dead266 : fits 5 pool266 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool267 : List FTab := [4032,258048,266305,532671,2130495,16531716]

set_option maxHeartbeats 0 in
theorem dead267 : fits 5 pool267 = false :=
  replay_node (cs := [pool85]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead85])

def pool268 : List FTab := [4032,258048,266305,1065279,2130495,16523394]

set_option maxHeartbeats 0 in
theorem dead268 : fits 5 pool268 = false :=
  replay_node (cs := [pool86]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead86])

def pool269 : List FTab := [4032,258048,266305,1597887,2130495,16515072]

set_option maxHeartbeats 0 in
theorem dead269 : fits 5 pool269 = false :=
  replay_node (cs := [pool82,pool87]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead82, dead87])

def pool270 : List FTab := [4032,258048,266367,532610,1065220,16548415]

set_option maxHeartbeats 0 in
theorem dead270 : fits 5 pool270 = false :=
  replay_node (cs := [pool72]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead72])

def pool271 : List FTab := [4032,258048,266367,532610,1065279,16548360]

set_option maxHeartbeats 0 in
theorem dead271 : fits 5 pool271 = false :=
  replay_node (cs := [pool73]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead73])

def pool272 : List FTab := [4032,258048,266367,532610,2130440,16531775]

set_option maxHeartbeats 0 in
theorem dead272 : fits 5 pool272 = false :=
  replay_node (cs := [pool74,pool88]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead74, dead88])

def pool273 : List FTab := [4032,258048,266367,532610,2130495,16531716]

set_option maxHeartbeats 0 in
theorem dead273 : fits 5 pool273 = false :=
  replay_node (cs := [pool75]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead75])

def pool274 : List FTab := [4032,258048,266367,532671,1065220,16548360]

set_option maxHeartbeats 0 in
theorem dead274 : fits 5 pool274 = false :=
  replay_node (cs := [pool73]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead73])

def pool275 : List FTab := [4032,258048,266367,532671,2130440,16531716]

set_option maxHeartbeats 0 in
theorem dead275 : fits 5 pool275 = false :=
  replay_node (cs := [pool74,pool89]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead74, dead89])

def pool276 : List FTab := [4032,258048,266367,1065220,2130440,16523455]

set_option maxHeartbeats 0 in
theorem dead276 : fits 5 pool276 = false :=
  replay_node (cs := [pool74,pool90]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead74, dead90])

def pool277 : List FTab := [4032,258048,266367,1065220,2130495,16523394]

set_option maxHeartbeats 0 in
theorem dead277 : fits 5 pool277 = false :=
  replay_node (cs := [pool75]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead75])

def pool278 : List FTab := [4032,258048,266367,1065279,2130440,16523394]

set_option maxHeartbeats 0 in
theorem dead278 : fits 5 pool278 = false :=
  replay_node (cs := [pool74,pool91]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead74, dead91])

def pool279 : List FTab := [4032,258048,266367,1597830,2130440,16515135]

set_option maxHeartbeats 0 in
theorem dead279 : fits 5 pool279 = false :=
  replay_node (cs := [pool72,pool74,pool83,pool92]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead72, dead74, dead83, dead92])

def pool280 : List FTab := [4032,258048,266367,1597830,2130495,16515072]

set_option maxHeartbeats 0 in
theorem dead280 : fits 5 pool280 = false :=
  replay_node (cs := [pool72,pool75]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead72, dead75])

def pool281 : List FTab := [4032,258048,266367,1597887,2130440,16515072]

set_option maxHeartbeats 0 in
theorem dead281 : fits 5 pool281 = false :=
  replay_node (cs := [pool73,pool74,pool84,pool93]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead73, dead74, dead84, dead93])

def pool282 : List FTab := [4032,258111,266305,532610,1065279,16548360]

set_option maxHeartbeats 0 in
theorem dead282 : fits 5 pool282 = false :=
  replay_node (cs := [pool76]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead76])

def pool283 : List FTab := [4032,258111,266305,532610,2130440,16531775]

set_option maxHeartbeats 0 in
theorem dead283 : fits 5 pool283 = false :=
  replay_node (cs := [pool77,pool88]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead77, dead88])

def pool284 : List FTab := [4032,258111,266305,532671,1065220,16548360]

set_option maxHeartbeats 0 in
theorem dead284 : fits 5 pool284 = false :=
  replay_node (cs := [pool76]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead76])

def pool285 : List FTab := [4032,258111,266305,532671,2130440,16531716]

set_option maxHeartbeats 0 in
theorem dead285 : fits 5 pool285 = false :=
  replay_node (cs := [pool77,pool89]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead77, dead89])

def pool286 : List FTab := [4032,258111,266305,1065220,2130440,16523455]

set_option maxHeartbeats 0 in
theorem dead286 : fits 5 pool286 = false :=
  replay_node (cs := [pool77,pool90]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead77, dead90])

def pool287 : List FTab := [4032,258111,266305,1065279,2130440,16523394]

set_option maxHeartbeats 0 in
theorem dead287 : fits 5 pool287 = false :=
  replay_node (cs := [pool77,pool91]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead77, dead91])

def pool288 : List FTab := [4032,258111,266305,1597830,2130440,16515135]

set_option maxHeartbeats 0 in
theorem dead288 : fits 5 pool288 = false :=
  replay_node (cs := [pool77,pool92]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead77, dead92])

def pool289 : List FTab := [4032,258111,266305,1597887,2130440,16515072]

set_option maxHeartbeats 0 in
theorem dead289 : fits 5 pool289 = false :=
  replay_node (cs := [pool76,pool77,pool82,pool93]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead76, dead77, dead82, dead93])

def pool290 : List FTab := [4032,262207,266305,532610,1065220,2355720]

set_option maxHeartbeats 0 in
theorem dead290 : fits 5 pool290 = false :=
  replay_node (cs := [pool78,pool80]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead78, dead80])

def pool291 : List FTab := [4032,262207,520257,532610,1065220,2130440]

set_option maxHeartbeats 0 in
theorem dead291 : fits 5 pool291 = false :=
  replay_node (cs := [pool79,pool80]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead79, dead80])

def pool292 : List FTab := [4032,266305,532610,1065279,2355775,16515072]

set_option maxHeartbeats 0 in
theorem dead292 : fits 5 pool292 = false :=
  replay_node (cs := [pool82]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead82])

def pool293 : List FTab := [4032,266305,532671,1065220,2355775,16515072]

set_option maxHeartbeats 0 in
theorem dead293 : fits 5 pool293 = false :=
  replay_node (cs := [pool82]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead82])

def pool294 : List FTab := [4032,266305,532671,1065279,2355720,16515072]

set_option maxHeartbeats 0 in
theorem dead294 : fits 5 pool294 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool295 : List FTab := [4032,266367,532610,1065220,2355720,16515135]

set_option maxHeartbeats 0 in
theorem dead295 : fits 5 pool295 = false :=
  replay_node (cs := [pool83]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead83])

def pool296 : List FTab := [4032,266367,532610,1065279,2355720,16515072]

set_option maxHeartbeats 0 in
theorem dead296 : fits 5 pool296 = false :=
  replay_node (cs := [pool84]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead84])

def pool297 : List FTab := [4032,266367,532671,1065220,2355720,16515072]

set_option maxHeartbeats 0 in
theorem dead297 : fits 5 pool297 = false :=
  replay_node (cs := [pool84]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead84])

def pool298 : List FTab := [4032,520257,532610,1065279,2130495,16515072]

set_option maxHeartbeats 0 in
theorem dead298 : fits 5 pool298 = false :=
  replay_node (cs := [pool86,pool87]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead86, dead87])

def pool299 : List FTab := [4032,520257,532671,1065220,2130495,16515072]

set_option maxHeartbeats 0 in
theorem dead299 : fits 5 pool299 = false :=
  replay_node (cs := [pool85,pool87]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead85, dead87])

def pool300 : List FTab := [4032,520257,532671,1065279,2130440,16515072]

set_option maxHeartbeats 0 in
theorem dead300 : fits 5 pool300 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool301 : List FTab := [4032,520319,532610,1065220,2130440,16515135]

set_option maxHeartbeats 0 in
theorem dead301 : fits 5 pool301 = false :=
  replay_node (cs := [pool88,pool90,pool92]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead88, dead90, dead92])

def pool302 : List FTab := [4032,520319,532610,1065279,2130440,16515072]

set_option maxHeartbeats 0 in
theorem dead302 : fits 5 pool302 = false :=
  replay_node (cs := [pool88,pool91,pool93]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead88, dead91, dead93])

def pool303 : List FTab := [4032,520319,532671,1065220,2130440,16515072]

set_option maxHeartbeats 0 in
theorem dead303 : fits 5 pool303 = false :=
  replay_node (cs := [pool89,pool90,pool93]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead89, dead90, dead93])

def pool304 : List FTab := [4095,258048,266305,532610,1065220,16548415]

set_option maxHeartbeats 0 in
theorem dead304 : fits 5 pool304 = false :=
  replay_node (cs := [pool94]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead94])

def pool305 : List FTab := [4095,258048,266305,532610,1065279,16548360]

set_option maxHeartbeats 0 in
theorem dead305 : fits 5 pool305 = false :=
  replay_node (cs := [pool95]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead95])

def pool306 : List FTab := [4095,258048,266305,532610,2130440,16531775]

set_option maxHeartbeats 0 in
theorem dead306 : fits 5 pool306 = false :=
  replay_node (cs := [pool96,pool106]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead96, dead106])

def pool307 : List FTab := [4095,258048,266305,532610,2130495,16531716]

set_option maxHeartbeats 0 in
theorem dead307 : fits 5 pool307 = false :=
  replay_node (cs := [pool97,pool107]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead97, dead107])

def pool308 : List FTab := [4095,258048,266305,532671,1065220,16548360]

set_option maxHeartbeats 0 in
theorem dead308 : fits 5 pool308 = false :=
  replay_node (cs := [pool95]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead95])

def pool309 : List FTab := [4095,258048,266305,532671,2130440,16531716]

set_option maxHeartbeats 0 in
theorem dead309 : fits 5 pool309 = false :=
  replay_node (cs := [pool96,pool108]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead96, dead108])

def pool310 : List FTab := [4095,258048,266305,1065220,2130440,16523455]

set_option maxHeartbeats 0 in
theorem dead310 : fits 5 pool310 = false :=
  replay_node (cs := [pool96,pool109]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead96, dead109])

def pool311 : List FTab := [4095,258048,266305,1065220,2130495,16523394]

set_option maxHeartbeats 0 in
theorem dead311 : fits 5 pool311 = false :=
  replay_node (cs := [pool97,pool110]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead97, dead110])

def pool312 : List FTab := [4095,258048,266305,1065279,2130440,16523394]

set_option maxHeartbeats 0 in
theorem dead312 : fits 5 pool312 = false :=
  replay_node (cs := [pool96,pool111]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead96, dead111])

def pool313 : List FTab := [4095,258048,266305,1597830,2130440,16515135]

set_option maxHeartbeats 0 in
theorem dead313 : fits 5 pool313 = false :=
  replay_node (cs := [pool94,pool96,pool102,pool112]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead94, dead96, dead102, dead112])

def pool314 : List FTab := [4095,258048,266305,1597830,2130495,16515072]

set_option maxHeartbeats 0 in
theorem dead314 : fits 5 pool314 = false :=
  replay_node (cs := [pool94,pool97,pool103,pool113]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead94, dead97, dead103, dead113])

def pool315 : List FTab := [4095,258048,266305,1597887,2130440,16515072]

set_option maxHeartbeats 0 in
theorem dead315 : fits 5 pool315 = false :=
  replay_node (cs := [pool95,pool96,pool104,pool114]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead95, dead96, dead104, dead114])

def pool316 : List FTab := [4095,258048,266367,532610,1065220,16548360]

set_option maxHeartbeats 0 in
theorem dead316 : fits 5 pool316 = false :=
  replay_node (cs := [pool98]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead98])

def pool317 : List FTab := [4095,258048,266367,532610,2130440,16531716]

set_option maxHeartbeats 0 in
theorem dead317 : fits 5 pool317 = false :=
  replay_node (cs := [pool99,pool115]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead99, dead115])

def pool318 : List FTab := [4095,258048,266367,1065220,2130440,16523394]

set_option maxHeartbeats 0 in
theorem dead318 : fits 5 pool318 = false :=
  replay_node (cs := [pool99,pool116]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead99, dead116])

def pool319 : List FTab := [4095,258048,266367,1597830,2130440,16515072]

set_option maxHeartbeats 0 in
theorem dead319 : fits 5 pool319 = false :=
  replay_node (cs := [pool98,pool99,pool105,pool117]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead98, dead99, dead105, dead117])

def pool320 : List FTab := [4095,258111,266305,532610,1065220,16548360]

set_option maxHeartbeats 0 in
theorem dead320 : fits 5 pool320 = false :=
  replay_node (cs := [pool100]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead100])

def pool321 : List FTab := [4095,258111,266305,532610,2130440,16531716]

set_option maxHeartbeats 0 in
theorem dead321 : fits 5 pool321 = false :=
  replay_node (cs := [pool101,pool115]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead101, dead115])

def pool322 : List FTab := [4095,258111,266305,1065220,2130440,16523394]

set_option maxHeartbeats 0 in
theorem dead322 : fits 5 pool322 = false :=
  replay_node (cs := [pool101,pool116]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead101, dead116])

def pool323 : List FTab := [4095,258111,266305,1597830,2130440,16515072]

set_option maxHeartbeats 0 in
theorem dead323 : fits 5 pool323 = false :=
  replay_node (cs := [pool100,pool101,pool103,pool117]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead100, dead101, dead103, dead117])

def pool324 : List FTab := [4095,266305,532610,1065220,2355720,16515135]

set_option maxHeartbeats 0 in
theorem dead324 : fits 5 pool324 = false :=
  replay_node (cs := [pool102]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead102])

def pool325 : List FTab := [4095,266305,532610,1065220,2355775,16515072]

set_option maxHeartbeats 0 in
theorem dead325 : fits 5 pool325 = false :=
  replay_node (cs := [pool103]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead103])

def pool326 : List FTab := [4095,266305,532610,1065279,2355720,16515072]

set_option maxHeartbeats 0 in
theorem dead326 : fits 5 pool326 = false :=
  replay_node (cs := [pool104]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead104])

def pool327 : List FTab := [4095,266305,532671,1065220,2355720,16515072]

set_option maxHeartbeats 0 in
theorem dead327 : fits 5 pool327 = false :=
  replay_node (cs := [pool104]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead104])

def pool328 : List FTab := [4095,266367,532610,1065220,2355720,16515072]

set_option maxHeartbeats 0 in
theorem dead328 : fits 5 pool328 = false :=
  replay_node (cs := [pool105]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead105])

def pool329 : List FTab := [4095,520257,532610,1065220,2130440,16515135]

set_option maxHeartbeats 0 in
theorem dead329 : fits 5 pool329 = false :=
  replay_node (cs := [pool106,pool109,pool112]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead106, dead109, dead112])

def pool330 : List FTab := [4095,520257,532610,1065220,2130495,16515072]

set_option maxHeartbeats 0 in
theorem dead330 : fits 5 pool330 = false :=
  replay_node (cs := [pool107,pool110,pool113]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead107, dead110, dead113])

def pool331 : List FTab := [4095,520257,532610,1065279,2130440,16515072]

set_option maxHeartbeats 0 in
theorem dead331 : fits 5 pool331 = false :=
  replay_node (cs := [pool106,pool111,pool114]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead106, dead111, dead114])

def pool332 : List FTab := [4095,520257,532671,1065220,2130440,16515072]

set_option maxHeartbeats 0 in
theorem dead332 : fits 5 pool332 = false :=
  replay_node (cs := [pool108,pool109,pool114]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead108, dead109, dead114])

def pool333 : List FTab := [4095,520319,532610,1065220,2130440,16515072]

set_option maxHeartbeats 0 in
theorem dead333 : fits 5 pool333 = false :=
  replay_node (cs := [pool115,pool116,pool117]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead115, dead116, dead117])

def pool334 : List FTab := [0,63,4032,258048,266305,1597830,16548360]

set_option maxHeartbeats 0 in
theorem dead334 : fits 6 pool334 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool335 : List FTab := [0,63,4032,258048,266305,2130440,16540038]

set_option maxHeartbeats 0 in
theorem dead335 : fits 6 pool335 = false :=
  replay_node (cs := [pool118]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead118])

def pool336 : List FTab := [0,63,4032,266305,1597830,2355720,16515072]

set_option maxHeartbeats 0 in
theorem dead336 : fits 6 pool336 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool337 : List FTab := [0,63,4032,520257,532610,2130440,16531716]

set_option maxHeartbeats 0 in
theorem dead337 : fits 6 pool337 = false :=
  replay_node (cs := [pool118]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead118])

def pool338 : List FTab := [0,63,4032,520257,1065220,2130440,16523394]

set_option maxHeartbeats 0 in
theorem dead338 : fits 6 pool338 = false :=
  replay_node (cs := [pool118]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead118])

def pool339 : List FTab := [0,63,4032,520257,1597830,2130440,16515072]

set_option maxHeartbeats 0 in
theorem dead339 : fits 6 pool339 = false :=
  replay_node (cs := [pool118]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead118])

def pool340 : List FTab := [63,512,4032,258048,266305,532610,16531716]

set_option maxHeartbeats 0 in
theorem dead340 : fits 6 pool340 = false :=
  replay_node (cs := [pool119,pool120,pool129,pool130,pool156,pool164,pool258]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead119, dead120, dead129, dead130, dead156, dead164, dead258])

def pool341 : List FTab := [63,512,4032,258048,266305,1065220,16523394]

set_option maxHeartbeats 0 in
theorem dead341 : fits 6 pool341 = false :=
  replay_node (cs := [pool119,pool121,pool131,pool132,pool157,pool165,pool259]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead119, dead121, dead131, dead132, dead157, dead165, dead259])

def pool342 : List FTab := [63,512,4032,258048,266305,1597830,16515072]

set_option maxHeartbeats 0 in
theorem dead342 : fits 6 pool342 = false :=
  replay_node (cs := [pool119,pool122,pool134,pool140,pool158,pool166,pool260]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead119, dead122, dead134, dead140, dead158, dead166, dead260])

def pool343 : List FTab := [63,512,4032,520257,532610,1065220,16515072]

set_option maxHeartbeats 0 in
theorem dead343 : fits 6 pool343 = false :=
  replay_node (cs := [pool120,pool121,pool122,pool193,pool194,pool207,pool245,pool261]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead120, dead121, dead122, dead193, dead194, dead207, dead245, dead261])

def pool344 : List FTab := [63,4032,24576,266305,1597830,2130440,16515072]

set_option maxHeartbeats 0 in
theorem dead344 : fits 6 pool344 = false :=
  replay_node (cs := [pool123,pool124,pool125,pool177,pool192,pool252,pool262]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead123, dead124, dead125, dead177, dead192, dead252, dead262])

def pool345 : List FTab := [63,4032,258048,262144,266305,1597830,2130440]

set_option maxHeartbeats 0 in
theorem dead345 : fits 6 pool345 = false :=
  replay_node (cs := [pool127,pool133,pool141,pool169,pool170,pool253,pool263]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead127, dead133, dead141, dead169, dead170, dead253, dead263])

def pool346 : List FTab := [63,4032,258048,262144,532610,1065220,2396745]

set_option maxHeartbeats 0 in
theorem dead346 : fits 6 pool346 = false :=
  replay_node (cs := [pool127,pool160,pool161,pool171,pool254,pool264]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead127, dead160, dead161, dead171, dead254, dead264])

def pool347 : List FTab := [63,4032,258048,262208,532610,1065220,2130440]

set_option maxHeartbeats 0 in
theorem dead347 : fits 6 pool347 = false :=
  replay_node (cs := [pool128,pool172,pool265]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead128, dead172, dead265])

def pool348 : List FTab := [63,4032,258048,266305,532610,1065220,2392584]

set_option maxHeartbeats 0 in
theorem dead348 : fits 6 pool348 = false :=
  replay_node (cs := [pool133]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead133])

def pool349 : List FTab := [63,4032,258048,266305,532610,1065220,16515584]

set_option maxHeartbeats 0 in
theorem dead349 : fits 6 pool349 = false :=
  replay_node (cs := [pool129,pool131,pool134,pool193]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead129, dead131, dead134, dead193])

def pool350 : List FTab := [63,4032,258048,266305,532610,1065220,16548415]

set_option maxHeartbeats 0 in
theorem dead350 : fits 6 pool350 = false :=
  replay_node (cs := [pool135,pool270,pool304]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead135, dead270, dead304])

def pool351 : List FTab := [63,4032,258048,266305,532610,1065220,16556682]

set_option maxHeartbeats 0 in
theorem dead351 : fits 6 pool351 = false :=
  replay_node (cs := [pool136]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead136])

def pool352 : List FTab := [63,4032,258048,266305,532610,1065220,16565004]

set_option maxHeartbeats 0 in
theorem dead352 : fits 6 pool352 = false :=
  replay_node (cs := [pool137]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead137])

def pool353 : List FTab := [63,4032,258048,266305,532610,1065279,16548360]

set_option maxHeartbeats 0 in
theorem dead353 : fits 6 pool353 = false :=
  replay_node (cs := [pool139,pool266,pool271,pool282,pool305]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead139, dead266, dead271, dead282, dead305])

def pool354 : List FTab := [63,4032,258048,266305,532610,1065732,16515072]

set_option maxHeartbeats 0 in
theorem dead354 : fits 6 pool354 = false :=
  replay_node (cs := [pool129,pool132,pool140,pool194]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead129, dead132, dead140, dead194])

def pool355 : List FTab := [63,4032,258048,266305,532610,1327364,2130440]

set_option maxHeartbeats 0 in
theorem dead355 : fits 6 pool355 = false :=
  replay_node (cs := [pool141,pool160,pool175,pool195]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead141, dead160, dead175, dead195])

def pool356 : List FTab := [63,4032,258048,266305,532610,1597830,16548360]

set_option maxHeartbeats 0 in
theorem dead356 : fits 6 pool356 = false :=
  replay_node (cs := [pool136]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead136])

def pool357 : List FTab := [63,4032,258048,266305,532610,2130440,16531775]

set_option maxHeartbeats 0 in
theorem dead357 : fits 6 pool357 = false :=
  replay_node (cs := [pool143,pool196,pool272,pool283,pool306]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead143, dead196, dead272, dead283, dead306])

def pool358 : List FTab := [63,4032,258048,266305,532610,2130440,16540038]

set_option maxHeartbeats 0 in
theorem dead358 : fits 6 pool358 = false :=
  replay_node (cs := [pool147,pool197]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead147, dead197])

def pool359 : List FTab := [63,4032,258048,266305,532610,2130495,16531716]

set_option maxHeartbeats 0 in
theorem dead359 : fits 6 pool359 = false :=
  replay_node (cs := [pool144,pool198,pool267,pool273,pool307]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead144, dead198, dead267, dead273, dead307])

def pool360 : List FTab := [63,4032,258048,266305,532610,2355720,16531716]

set_option maxHeartbeats 0 in
theorem dead360 : fits 6 pool360 = false :=
  replay_node (cs := [pool145,pool199]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead145, dead199])

def pool361 : List FTab := [63,4032,258048,266305,532610,2396745,16531716]

set_option maxHeartbeats 0 in
theorem dead361 : fits 6 pool361 = false :=
  replay_node (cs := [pool146,pool200]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead146, dead200])

def pool362 : List FTab := [63,4032,258048,266305,532610,2663050,16531716]

set_option maxHeartbeats 0 in
theorem dead362 : fits 6 pool362 = false :=
  replay_node (cs := [pool147,pool202]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead147, dead202])

def pool363 : List FTab := [63,4032,258048,266305,532610,3195660,16531716]

set_option maxHeartbeats 0 in
theorem dead363 : fits 6 pool363 = false :=
  replay_node (cs := [pool148,pool203]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead148, dead203])

def pool364 : List FTab := [63,4032,258048,266305,532610,16531716,16548360]

set_option maxHeartbeats 0 in
theorem dead364 : fits 6 pool364 = false :=
  replay_node (cs := [pool150,pool204]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead150, dead204])

def pool365 : List FTab := [63,4032,258048,266305,532610,16531716,16565004]

set_option maxHeartbeats 0 in
theorem dead365 : fits 6 pool365 = false :=
  replay_node (cs := [pool152,pool205]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead152, dead205])

def pool366 : List FTab := [63,4032,258048,266305,532671,1065220,16548360]

set_option maxHeartbeats 0 in
theorem dead366 : fits 6 pool366 = false :=
  replay_node (cs := [pool139,pool266,pool274,pool284,pool308]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead139, dead266, dead274, dead284, dead308])

def pool367 : List FTab := [63,4032,258048,266305,532671,2130440,16531716]

set_option maxHeartbeats 0 in
theorem dead367 : fits 6 pool367 = false :=
  replay_node (cs := [pool143,pool206,pool267,pool275,pool285,pool309]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead143, dead206, dead267, dead275, dead285, dead309])

def pool368 : List FTab := [63,4032,258048,266305,533122,1065220,16515072]

set_option maxHeartbeats 0 in
theorem dead368 : fits 6 pool368 = false :=
  replay_node (cs := [pool130,pool131,pool140,pool207]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead130, dead131, dead140, dead207])

def pool369 : List FTab := [63,4032,258048,266305,794754,1065220,2130440]

set_option maxHeartbeats 0 in
theorem dead369 : fits 6 pool369 = false :=
  replay_node (cs := [pool141,pool161,pool176,pool208]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead141, dead161, dead176, dead208])

def pool370 : List FTab := [63,4032,258048,266305,1065220,1597830,16548360]

set_option maxHeartbeats 0 in
theorem dead370 : fits 6 pool370 = false :=
  replay_node (cs := [pool137]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead137])

def pool371 : List FTab := [63,4032,258048,266305,1065220,2130440,16523455]

set_option maxHeartbeats 0 in
theorem dead371 : fits 6 pool371 = false :=
  replay_node (cs := [pool143,pool209,pool276,pool286,pool310]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead143, dead209, dead276, dead286, dead310])

def pool372 : List FTab := [63,4032,258048,266305,1065220,2130440,16540038]

set_option maxHeartbeats 0 in
theorem dead372 : fits 6 pool372 = false :=
  replay_node (cs := [pool148,pool210]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead148, dead210])

def pool373 : List FTab := [63,4032,258048,266305,1065220,2130495,16523394]

set_option maxHeartbeats 0 in
theorem dead373 : fits 6 pool373 = false :=
  replay_node (cs := [pool144,pool211,pool268,pool277,pool311]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead144, dead211, dead268, dead277, dead311])

def pool374 : List FTab := [63,4032,258048,266305,1065220,2355720,16523394]

set_option maxHeartbeats 0 in
theorem dead374 : fits 6 pool374 = false :=
  replay_node (cs := [pool145,pool212]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead145, dead212])

def pool375 : List FTab := [63,4032,258048,266305,1065220,2396745,16523394]

set_option maxHeartbeats 0 in
theorem dead375 : fits 6 pool375 = false :=
  replay_node (cs := [pool146,pool213]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead146, dead213])

def pool376 : List FTab := [63,4032,258048,266305,1065220,2663050,16523394]

set_option maxHeartbeats 0 in
theorem dead376 : fits 6 pool376 = false :=
  replay_node (cs := [pool147,pool215]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead147, dead215])

def pool377 : List FTab := [63,4032,258048,266305,1065220,3195660,16523394]

set_option maxHeartbeats 0 in
theorem dead377 : fits 6 pool377 = false :=
  replay_node (cs := [pool148,pool216]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead148, dead216])

def pool378 : List FTab := [63,4032,258048,266305,1065220,16523394,16548360]

set_option maxHeartbeats 0 in
theorem dead378 : fits 6 pool378 = false :=
  replay_node (cs := [pool150,pool217]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead150, dead217])

def pool379 : List FTab := [63,4032,258048,266305,1065220,16523394,16556682]

set_option maxHeartbeats 0 in
theorem dead379 : fits 6 pool379 = false :=
  replay_node (cs := [pool151,pool218]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead151, dead218])

def pool380 : List FTab := [63,4032,258048,266305,1065279,2130440,16523394]

set_option maxHeartbeats 0 in
theorem dead380 : fits 6 pool380 = false :=
  replay_node (cs := [pool143,pool219,pool268,pool278,pool287,pool312]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead143, dead219, dead268, dead278, dead287, dead312])

def pool381 : List FTab := [63,4032,258048,266305,1597830,2130440,16515135]

set_option maxHeartbeats 0 in
theorem dead381 : fits 6 pool381 = false :=
  replay_node (cs := [pool135,pool143,pool178,pool220,pool279,pool288,pool313]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead135, dead143, dead178, dead220, dead279, dead288, dead313])

def pool382 : List FTab := [63,4032,258048,266305,1597830,2130440,16519104]

set_option maxHeartbeats 0 in
theorem dead382 : fits 6 pool382 = false :=
  replay_node (cs := [pool128,pool179,pool221,pool255]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead128, dead179, dead221, dead255])

def pool383 : List FTab := [63,4032,258048,266305,1597830,2130440,16523394]

set_option maxHeartbeats 0 in
theorem dead383 : fits 6 pool383 = false :=
  replay_node (cs := [pool136,pool142,pool180,pool222]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead136, dead142, dead180, dead222])

def pool384 : List FTab := [63,4032,258048,266305,1597830,2130440,16531716]

set_option maxHeartbeats 0 in
theorem dead384 : fits 6 pool384 = false :=
  replay_node (cs := [pool137,pool142,pool181,pool223]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead137, dead142, dead181, dead223])

def pool385 : List FTab := [63,4032,258048,266305,1597830,2130440,16540038]

set_option maxHeartbeats 0 in
theorem dead385 : fits 6 pool385 = false :=
  replay_node (cs := [pool124,pool138,pool149,pool182,pool224]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead124, dead138, dead149, dead182, dead224])

def pool386 : List FTab := [63,4032,258048,266305,1597830,2130440,16548360]

set_option maxHeartbeats 0 in
theorem dead386 : fits 6 pool386 = false :=
  replay_node (cs := [pool183]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead183])

def pool387 : List FTab := [63,4032,258048,266305,1597830,2130440,16581648]

set_option maxHeartbeats 0 in
theorem dead387 : fits 6 pool387 = false :=
  replay_node (cs := [pool184]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead184])

def pool388 : List FTab := [63,4032,258048,266305,1597830,2130440,16648224]

set_option maxHeartbeats 0 in
theorem dead388 : fits 6 pool388 = false :=
  replay_node (cs := [pool185]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead185])

def pool389 : List FTab := [63,4032,258048,266305,1597830,2130495,16515072]

set_option maxHeartbeats 0 in
theorem dead389 : fits 6 pool389 = false :=
  replay_node (cs := [pool135,pool144,pool186,pool225,pool269,pool280,pool314]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead135, dead144, dead186, dead225, dead269, dead280, dead314])

def pool390 : List FTab := [63,4032,258048,266305,1597830,2355720,16515072]

set_option maxHeartbeats 0 in
theorem dead390 : fits 6 pool390 = false :=
  replay_node (cs := [pool145,pool226]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead145, dead226])

def pool391 : List FTab := [63,4032,258048,266305,1597830,2396745,16515072]

set_option maxHeartbeats 0 in
theorem dead391 : fits 6 pool391 = false :=
  replay_node (cs := [pool127,pool146,pool187,pool227]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead127, dead146, dead187, dead227])

def pool392 : List FTab := [63,4032,258048,266305,1597830,2663050,16515072]

set_option maxHeartbeats 0 in
theorem dead392 : fits 6 pool392 = false :=
  replay_node (cs := [pool136,pool147,pool229]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead136, dead147, dead229])

def pool393 : List FTab := [63,4032,258048,266305,1597830,3195660,16515072]

set_option maxHeartbeats 0 in
theorem dead393 : fits 6 pool393 = false :=
  replay_node (cs := [pool137,pool148,pool230]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead137, dead148, dead230])

def pool394 : List FTab := [63,4032,258048,266305,1597830,3728270,16515072]

set_option maxHeartbeats 0 in
theorem dead394 : fits 6 pool394 = false :=
  replay_node (cs := [pool125,pool138,pool149,pool231]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead125, dead138, dead149, dead231])

def pool395 : List FTab := [63,4032,258048,266305,1597830,4260880,16548360]

set_option maxHeartbeats 0 in
theorem dead395 : fits 6 pool395 = false :=
  replay_node (cs := [pool188]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead188])

def pool396 : List FTab := [63,4032,258048,266305,1597830,8521760,16548360]

set_option maxHeartbeats 0 in
theorem dead396 : fits 6 pool396 = false :=
  replay_node (cs := [pool189]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead189])

def pool397 : List FTab := [63,4032,258048,266305,1597830,16515072,16548360]

set_option maxHeartbeats 0 in
theorem dead397 : fits 6 pool397 = false :=
  replay_node (cs := [pool150,pool232]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead150, dead232])

def pool398 : List FTab := [63,4032,258048,266305,1597830,16548360]

set_option maxHeartbeats 0 in
theorem dead398 : fits 6 pool398 = false :=
  replay_node (cs := [pool123,pool135,pool138,pool139,pool154,pool162,pool167,pool173,pool246]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead123, dead135, dead138, dead139, dead154, dead162, dead167, dead173, dead246])

def pool399 : List FTab := [63,4032,258048,266305,1597830,16548360,16777215]

set_option maxHeartbeats 0 in
theorem dead399 : fits 6 pool399 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool400 : List FTab := [63,4032,258048,266305,1597887,2130440,16515072]

set_option maxHeartbeats 0 in
theorem dead400 : fits 6 pool400 = false :=
  replay_node (cs := [pool139,pool143,pool190,pool233,pool269,pool281,pool289,pool315]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead139, dead143, dead190, dead233, dead269, dead281, dead289, dead315])

def pool401 : List FTab := [63,4032,258048,266305,2130440,4260880,16540038]

set_option maxHeartbeats 0 in
theorem dead401 : fits 6 pool401 = false :=
  replay_node (cs := [pool234]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead234])

def pool402 : List FTab := [63,4032,258048,266305,2130440,8521760,16540038]

set_option maxHeartbeats 0 in
theorem dead402 : fits 6 pool402 = false :=
  replay_node (cs := [pool235]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead235])

def pool403 : List FTab := [63,4032,258048,266305,2130440,16515072,16540038]

set_option maxHeartbeats 0 in
theorem dead403 : fits 6 pool403 = false :=
  replay_node (cs := [pool150,pool236]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead150, dead236])

def pool404 : List FTab := [63,4032,258048,266305,2130440,16523394,16531716]

set_option maxHeartbeats 0 in
theorem dead404 : fits 6 pool404 = false :=
  replay_node (cs := [pool142,pool237]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead142, dead237])

def pool405 : List FTab := [63,4032,258048,266305,2130440,16523394,16540038]

set_option maxHeartbeats 0 in
theorem dead405 : fits 6 pool405 = false :=
  replay_node (cs := [pool151,pool238]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead151, dead238])

def pool406 : List FTab := [63,4032,258048,266305,2130440,16531716,16540038]

set_option maxHeartbeats 0 in
theorem dead406 : fits 6 pool406 = false :=
  replay_node (cs := [pool152,pool239]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead152, dead239])

def pool407 : List FTab := [63,4032,258048,266305,2130440,16540038]

set_option maxHeartbeats 0 in
theorem dead407 : fits 6 pool407 = false :=
  replay_node (cs := [pool119,pool124,pool143,pool144,pool145,pool146,pool153,pool155,pool159,pool163,pool168,pool174,pool240,pool247]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead119, dead124, dead143, dead144, dead145, dead146, dead153, dead155, dead159, dead163, dead168, dead174, dead240, dead247])

def pool408 : List FTab := [63,4032,258048,266305,2130440,16540038,16777215]

set_option maxHeartbeats 0 in
theorem dead408 : fits 6 pool408 = false :=
  replay_node (cs := [pool241]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead241])

def pool409 : List FTab := [63,4032,258048,266367,532610,1065220,16548360]

set_option maxHeartbeats 0 in
theorem dead409 : fits 6 pool409 = false :=
  replay_node (cs := [pool154,pool270,pool271,pool274,pool316]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead154, dead270, dead271, dead274, dead316])

def pool410 : List FTab := [63,4032,258048,266367,532610,2130440,16531716]

set_option maxHeartbeats 0 in
theorem dead410 : fits 6 pool410 = false :=
  replay_node (cs := [pool155,pool242,pool272,pool273,pool275,pool317]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead155, dead242, dead272, dead273, dead275, dead317])

def pool411 : List FTab := [63,4032,258048,266367,1065220,2130440,16523394]

set_option maxHeartbeats 0 in
theorem dead411 : fits 6 pool411 = false :=
  replay_node (cs := [pool155,pool243,pool276,pool277,pool278,pool318]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead155, dead243, dead276, dead277, dead278, dead318])

def pool412 : List FTab := [63,4032,258048,266367,1597830,2130440,16515072]

set_option maxHeartbeats 0 in
theorem dead412 : fits 6 pool412 = false :=
  replay_node (cs := [pool154,pool155,pool191,pool244,pool279,pool280,pool281,pool319]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead154, dead155, dead191, dead244, dead279, dead280, dead281, dead319])

def pool413 : List FTab := [63,4032,258048,266817,532610,1065220,16515072]

set_option maxHeartbeats 0 in
theorem dead413 : fits 6 pool413 = false :=
  replay_node (cs := [pool156,pool157,pool158,pool245]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead156, dead157, dead158, dead245])

def pool414 : List FTab := [63,4032,258048,520257,532610,2130440,16531716]

set_option maxHeartbeats 0 in
theorem dead414 : fits 6 pool414 = false :=
  replay_node (cs := [pool159,pool199]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead159, dead199])

def pool415 : List FTab := [63,4032,258048,520257,1065220,2130440,16523394]

set_option maxHeartbeats 0 in
theorem dead415 : fits 6 pool415 = false :=
  replay_node (cs := [pool159,pool212]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead159, dead212])

def pool416 : List FTab := [63,4032,258048,520257,1597830,2130440,16515072]

set_option maxHeartbeats 0 in
theorem dead416 : fits 6 pool416 = false :=
  replay_node (cs := [pool159,pool226]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead159, dead226])

def pool417 : List FTab := [63,4032,258111,266305,532610,1065220,16548360]

set_option maxHeartbeats 0 in
theorem dead417 : fits 6 pool417 = false :=
  replay_node (cs := [pool162,pool282,pool284,pool320]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead162, dead282, dead284, dead320])

def pool418 : List FTab := [63,4032,258111,266305,532610,2130440,16531716]

set_option maxHeartbeats 0 in
theorem dead418 : fits 6 pool418 = false :=
  replay_node (cs := [pool163,pool242,pool283,pool285,pool321]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead163, dead242, dead283, dead285, dead321])

def pool419 : List FTab := [63,4032,258111,266305,1065220,2130440,16523394]

set_option maxHeartbeats 0 in
theorem dead419 : fits 6 pool419 = false :=
  replay_node (cs := [pool163,pool243,pool286,pool287,pool322]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead163, dead243, dead286, dead287, dead322])

def pool420 : List FTab := [63,4032,258111,266305,1597830,2130440,16515072]

set_option maxHeartbeats 0 in
theorem dead420 : fits 6 pool420 = false :=
  replay_node (cs := [pool162,pool163,pool186,pool244,pool288,pool289,pool323]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead162, dead163, dead186, dead244, dead288, dead289, dead323])

def pool421 : List FTab := [63,4032,258560,266305,532610,1065220,16515072]

set_option maxHeartbeats 0 in
theorem dead421 : fits 6 pool421 = false :=
  replay_node (cs := [pool164,pool165,pool166,pool245]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead164, dead165, dead166, dead245])

def pool422 : List FTab := [63,4032,262080,266305,532610,1065220,16548360]

set_option maxHeartbeats 0 in
theorem dead422 : fits 6 pool422 = false :=
  replay_node (cs := [pool167]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead167])

def pool423 : List FTab := [63,4032,262080,266305,532610,2130440,16531716]

set_option maxHeartbeats 0 in
theorem dead423 : fits 6 pool423 = false :=
  replay_node (cs := [pool168]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead168])

def pool424 : List FTab := [63,4032,262080,266305,1065220,2130440,16523394]

set_option maxHeartbeats 0 in
theorem dead424 : fits 6 pool424 = false :=
  replay_node (cs := [pool168]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead168])

def pool425 : List FTab := [63,4032,262080,266305,1597830,2130440,16515072]

set_option maxHeartbeats 0 in
theorem dead425 : fits 6 pool425 = false :=
  replay_node (cs := [pool126,pool167,pool168,pool255]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead126, dead167, dead168, dead255])

def pool426 : List FTab := [63,4032,262144,266305,532610,1065220,2355720]

set_option maxHeartbeats 0 in
theorem dead426 : fits 6 pool426 = false :=
  replay_node (cs := [pool169,pool171,pool175,pool176,pool256,pool290]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead169, dead171, dead175, dead176, dead256, dead290])

def pool427 : List FTab := [63,4032,262144,520257,532610,1065220,2130440]

set_option maxHeartbeats 0 in
theorem dead427 : fits 6 pool427 = false :=
  replay_node (cs := [pool170,pool171,pool195,pool208,pool257,pool291]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead170, dead171, dead195, dead208, dead257, dead291])

def pool428 : List FTab := [63,4032,266305,520257,532610,1065220,16548360]

set_option maxHeartbeats 0 in
theorem dead428 : fits 6 pool428 = false :=
  replay_node (cs := [pool173]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead173])

def pool429 : List FTab := [63,4032,266305,520257,532610,2130440,16531716]

set_option maxHeartbeats 0 in
theorem dead429 : fits 6 pool429 = false :=
  replay_node (cs := [pool174,pool200]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead174, dead200])

def pool430 : List FTab := [63,4032,266305,520257,1065220,2130440,16523394]

set_option maxHeartbeats 0 in
theorem dead430 : fits 6 pool430 = false :=
  replay_node (cs := [pool174,pool213]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead174, dead213])

def pool431 : List FTab := [63,4032,266305,520257,1597830,2130440,16515072]

set_option maxHeartbeats 0 in
theorem dead431 : fits 6 pool431 = false :=
  replay_node (cs := [pool170,pool173,pool174,pool187,pool227]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead170, dead173, dead174, dead187, dead227])

def pool432 : List FTab := [63,4032,266305,532610,1065220,2355720,16515135]

set_option maxHeartbeats 0 in
theorem dead432 : fits 6 pool432 = false :=
  replay_node (cs := [pool178,pool295,pool324]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead178, dead295, dead324])

def pool433 : List FTab := [63,4032,266305,532610,1065220,2355720,16519104]

set_option maxHeartbeats 0 in
theorem dead433 : fits 6 pool433 = false :=
  replay_node (cs := [pool172,pool179]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead172, dead179])

def pool434 : List FTab := [63,4032,266305,532610,1065220,2355720,16523394]

set_option maxHeartbeats 0 in
theorem dead434 : fits 6 pool434 = false :=
  replay_node (cs := [pool180]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead180])

def pool435 : List FTab := [63,4032,266305,532610,1065220,2355720,16531716]

set_option maxHeartbeats 0 in
theorem dead435 : fits 6 pool435 = false :=
  replay_node (cs := [pool181]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead181])

def pool436 : List FTab := [63,4032,266305,532610,1065220,2355720,16548360]

set_option maxHeartbeats 0 in
theorem dead436 : fits 6 pool436 = false :=
  replay_node (cs := [pool183]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead183])

def pool437 : List FTab := [63,4032,266305,532610,1065220,2355720,16581648]

set_option maxHeartbeats 0 in
theorem dead437 : fits 6 pool437 = false :=
  replay_node (cs := [pool184]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead184])

def pool438 : List FTab := [63,4032,266305,532610,1065220,2355720,16648224]

set_option maxHeartbeats 0 in
theorem dead438 : fits 6 pool438 = false :=
  replay_node (cs := [pool185]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead185])

def pool439 : List FTab := [63,4032,266305,532610,1065220,2355775,16515072]

set_option maxHeartbeats 0 in
theorem dead439 : fits 6 pool439 = false :=
  replay_node (cs := [pool186,pool292,pool293,pool325]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead186, dead292, dead293, dead325])

def pool440 : List FTab := [63,4032,266305,532610,1065220,2617929,16515072]

set_option maxHeartbeats 0 in
theorem dead440 : fits 6 pool440 = false :=
  replay_node (cs := [pool171,pool187]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead171, dead187])

def pool441 : List FTab := [63,4032,266305,532610,1065220,4453392,16548360]

set_option maxHeartbeats 0 in
theorem dead441 : fits 6 pool441 = false :=
  replay_node (cs := [pool188]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead188])

def pool442 : List FTab := [63,4032,266305,532610,1065220,8648736,16548360]

set_option maxHeartbeats 0 in
theorem dead442 : fits 6 pool442 = false :=
  replay_node (cs := [pool189]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead189])

def pool443 : List FTab := [63,4032,266305,532610,1065279,2355720,16515072]

set_option maxHeartbeats 0 in
theorem dead443 : fits 6 pool443 = false :=
  replay_node (cs := [pool190,pool292,pool294,pool296,pool326]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead190, dead292, dead294, dead296, dead326])

def pool444 : List FTab := [63,4032,266305,532610,1597830,2355720,16515072]

set_option maxHeartbeats 0 in
theorem dead444 : fits 6 pool444 = false :=
  replay_node (cs := [pool180]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead180])

def pool445 : List FTab := [63,4032,266305,532671,1065220,2355720,16515072]

set_option maxHeartbeats 0 in
theorem dead445 : fits 6 pool445 = false :=
  replay_node (cs := [pool190,pool293,pool294,pool297,pool327]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead190, dead293, dead294, dead297, dead327])

def pool446 : List FTab := [63,4032,266305,1065220,1597830,2355720,16515072]

set_option maxHeartbeats 0 in
theorem dead446 : fits 6 pool446 = false :=
  replay_node (cs := [pool181]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead181])

def pool447 : List FTab := [63,4032,266305,1597830,2130440,2355720,16515072]

set_option maxHeartbeats 0 in
theorem dead447 : fits 6 pool447 = false :=
  replay_node (cs := [pool183]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead183])

def pool448 : List FTab := [63,4032,266305,1597830,2130440,4453392,16515072]

set_option maxHeartbeats 0 in
theorem dead448 : fits 6 pool448 = false :=
  replay_node (cs := [pool188]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead188])

def pool449 : List FTab := [63,4032,266305,1597830,2130440,8648736,16515072]

set_option maxHeartbeats 0 in
theorem dead449 : fits 6 pool449 = false :=
  replay_node (cs := [pool189]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead189])

def pool450 : List FTab := [63,4032,266305,1597830,2355720,4260880,16515072]

set_option maxHeartbeats 0 in
theorem dead450 : fits 6 pool450 = false :=
  replay_node (cs := [pool184]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead184])

def pool451 : List FTab := [63,4032,266305,1597830,2355720,8521760,16515072]

set_option maxHeartbeats 0 in
theorem dead451 : fits 6 pool451 = false :=
  replay_node (cs := [pool185]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead185])

def pool452 : List FTab := [63,4032,266305,1597830,2355720,16515072]

set_option maxHeartbeats 0 in
theorem dead452 : fits 6 pool452 = false :=
  replay_node (cs := [pool169,pool178,pool179,pool182,pool186,pool187,pool190,pool191,pool248]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead169, dead178, dead179, dead182, dead186, dead187, dead190, dead191, dead248])

def pool453 : List FTab := [63,4032,266305,1597830,2355720,16515072,16777215]

set_option maxHeartbeats 0 in
theorem dead453 : fits 6 pool453 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool454 : List FTab := [63,4032,266367,532610,1065220,2355720,16515072]

set_option maxHeartbeats 0 in
theorem dead454 : fits 6 pool454 = false :=
  replay_node (cs := [pool191,pool295,pool296,pool297,pool328]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead191, dead295, dead296, dead297, dead328])

def pool455 : List FTab := [63,4032,520257,532610,1065220,2130440,16515135]

set_option maxHeartbeats 0 in
theorem dead455 : fits 6 pool455 = false :=
  replay_node (cs := [pool196,pool209,pool220,pool301,pool329]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead196, dead209, dead220, dead301, dead329])

def pool456 : List FTab := [63,4032,520257,532610,1065220,2130440,16519104]

set_option maxHeartbeats 0 in
theorem dead456 : fits 6 pool456 = false :=
  replay_node (cs := [pool221]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead221])

def pool457 : List FTab := [63,4032,520257,532610,1065220,2130440,16523394]

set_option maxHeartbeats 0 in
theorem dead457 : fits 6 pool457 = false :=
  replay_node (cs := [pool197,pool215,pool222]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead197, dead215, dead222])

def pool458 : List FTab := [63,4032,520257,532610,1065220,2130440,16531716]

set_option maxHeartbeats 0 in
theorem dead458 : fits 6 pool458 = false :=
  replay_node (cs := [pool203,pool210,pool223]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead203, dead210, dead223])

def pool459 : List FTab := [63,4032,520257,532610,1065220,2130495,16515072]

set_option maxHeartbeats 0 in
theorem dead459 : fits 6 pool459 = false :=
  replay_node (cs := [pool198,pool211,pool225,pool298,pool299,pool330]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead198, dead211, dead225, dead298, dead299, dead330])

def pool460 : List FTab := [63,4032,520257,532610,1065220,2355720,16515072]

set_option maxHeartbeats 0 in
theorem dead460 : fits 6 pool460 = false :=
  replay_node (cs := [pool199,pool212,pool226]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead199, dead212, dead226])

def pool461 : List FTab := [63,4032,520257,532610,1065220,2396745,16515072]

set_option maxHeartbeats 0 in
theorem dead461 : fits 6 pool461 = false :=
  replay_node (cs := [pool200,pool213,pool227]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead200, dead213, dead227])

def pool462 : List FTab := [63,4032,520257,532610,1065220,2617929,16515072]

set_option maxHeartbeats 0 in
theorem dead462 : fits 6 pool462 = false :=
  replay_node (cs := [pool171,pool201,pool214,pool228]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead171, dead201, dead214, dead228])

def pool463 : List FTab := [63,4032,520257,532610,1065220,2663050,16515072]

set_option maxHeartbeats 0 in
theorem dead463 : fits 6 pool463 = false :=
  replay_node (cs := [pool202,pool215,pool229]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead202, dead215, dead229])

def pool464 : List FTab := [63,4032,520257,532610,1065220,3195660,16515072]

set_option maxHeartbeats 0 in
theorem dead464 : fits 6 pool464 = false :=
  replay_node (cs := [pool203,pool216,pool230]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead203, dead216, dead230])

def pool465 : List FTab := [63,4032,520257,532610,1065220,16515072,16548360]

set_option maxHeartbeats 0 in
theorem dead465 : fits 6 pool465 = false :=
  replay_node (cs := [pool204,pool217,pool232]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead204, dead217, dead232])

def pool466 : List FTab := [63,4032,520257,532610,1065279,2130440,16515072]

set_option maxHeartbeats 0 in
theorem dead466 : fits 6 pool466 = false :=
  replay_node (cs := [pool196,pool219,pool233,pool298,pool300,pool302,pool331]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead196, dead219, dead233, dead298, dead300, dead302, dead331])

def pool467 : List FTab := [63,4032,520257,532610,1597830,2130440,16515072]

set_option maxHeartbeats 0 in
theorem dead467 : fits 6 pool467 = false :=
  replay_node (cs := [pool197,pool222,pool229]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead197, dead222, dead229])

def pool468 : List FTab := [63,4032,520257,532610,2130440,4260880,16531716]

set_option maxHeartbeats 0 in
theorem dead468 : fits 6 pool468 = false :=
  replay_node (cs := [pool234]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead234])

def pool469 : List FTab := [63,4032,520257,532610,2130440,8521760,16531716]

set_option maxHeartbeats 0 in
theorem dead469 : fits 6 pool469 = false :=
  replay_node (cs := [pool235]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead235])

def pool470 : List FTab := [63,4032,520257,532610,2130440,16515072,16531716]

set_option maxHeartbeats 0 in
theorem dead470 : fits 6 pool470 = false :=
  replay_node (cs := [pool204,pool236,pool237]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead204, dead236, dead237])

def pool471 : List FTab := [63,4032,520257,532610,2130440,16531716]

set_option maxHeartbeats 0 in
theorem dead471 : fits 6 pool471 = false :=
  replay_node (cs := [pool120,pool196,pool197,pool198,pool201,pool202,pool205,pool206,pool239,pool240,pool242,pool249]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead120, dead196, dead197, dead198, dead201, dead202, dead205, dead206, dead239, dead240, dead242, dead249])

def pool472 : List FTab := [63,4032,520257,532610,2130440,16531716,16777215]

set_option maxHeartbeats 0 in
theorem dead472 : fits 6 pool472 = false :=
  replay_node (cs := [pool241]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead241])

def pool473 : List FTab := [63,4032,520257,532671,1065220,2130440,16515072]

set_option maxHeartbeats 0 in
theorem dead473 : fits 6 pool473 = false :=
  replay_node (cs := [pool206,pool209,pool233,pool299,pool300,pool303,pool332]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead206, dead209, dead233, dead299, dead300, dead303, dead332])

def pool474 : List FTab := [63,4032,520257,1065220,1597830,2130440,16515072]

set_option maxHeartbeats 0 in
theorem dead474 : fits 6 pool474 = false :=
  replay_node (cs := [pool210,pool223,pool230]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead210, dead223, dead230])

def pool475 : List FTab := [63,4032,520257,1065220,2130440,4260880,16523394]

set_option maxHeartbeats 0 in
theorem dead475 : fits 6 pool475 = false :=
  replay_node (cs := [pool234]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead234])

def pool476 : List FTab := [63,4032,520257,1065220,2130440,8521760,16523394]

set_option maxHeartbeats 0 in
theorem dead476 : fits 6 pool476 = false :=
  replay_node (cs := [pool235]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead235])

def pool477 : List FTab := [63,4032,520257,1065220,2130440,16515072,16523394]

set_option maxHeartbeats 0 in
theorem dead477 : fits 6 pool477 = false :=
  replay_node (cs := [pool217,pool236,pool237]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead217, dead236, dead237])

def pool478 : List FTab := [63,4032,520257,1065220,2130440,16523394]

set_option maxHeartbeats 0 in
theorem dead478 : fits 6 pool478 = false :=
  replay_node (cs := [pool121,pool209,pool210,pool211,pool214,pool216,pool218,pool219,pool238,pool240,pool243,pool250]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead121, dead209, dead210, dead211, dead214, dead216, dead218, dead219, dead238, dead240, dead243, dead250])

def pool479 : List FTab := [63,4032,520257,1065220,2130440,16523394,16777215]

set_option maxHeartbeats 0 in
theorem dead479 : fits 6 pool479 = false :=
  replay_node (cs := [pool241]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead241])

def pool480 : List FTab := [63,4032,520257,1597830,2130440,4260880,16515072]

set_option maxHeartbeats 0 in
theorem dead480 : fits 6 pool480 = false :=
  replay_node (cs := [pool234]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead234])

def pool481 : List FTab := [63,4032,520257,1597830,2130440,8521760,16515072]

set_option maxHeartbeats 0 in
theorem dead481 : fits 6 pool481 = false :=
  replay_node (cs := [pool235]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead235])

def pool482 : List FTab := [63,4032,520257,1597830,2130440,16515072]

set_option maxHeartbeats 0 in
theorem dead482 : fits 6 pool482 = false :=
  replay_node (cs := [pool122,pool170,pool220,pool221,pool224,pool225,pool228,pool231,pool232,pool233,pool236,pool240,pool244,pool251]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead122, dead170, dead220, dead221, dead224, dead225, dead228, dead231, dead232, dead233, dead236, dead240, dead244, dead251])

def pool483 : List FTab := [63,4032,520257,1597830,2130440,16515072,16777215]

set_option maxHeartbeats 0 in
theorem dead483 : fits 6 pool483 = false :=
  replay_node (cs := [pool241]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead241])

def pool484 : List FTab := [63,4032,520319,532610,1065220,2130440,16515072]

set_option maxHeartbeats 0 in
theorem dead484 : fits 6 pool484 = false :=
  replay_node (cs := [pool242,pool243,pool244,pool301,pool302,pool303,pool333]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead242, dead243, dead244, dead301, dead302, dead303, dead333])

def pool485 : List FTab := [63,4095,258048,266305,532610,1065220,16548360]

set_option maxHeartbeats 0 in
theorem dead485 : fits 6 pool485 = false :=
  replay_node (cs := [pool246,pool304,pool305,pool308,pool316,pool320]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead246, dead304, dead305, dead308, dead316, dead320])

def pool486 : List FTab := [63,4095,258048,266305,532610,2130440,16531716]

set_option maxHeartbeats 0 in
theorem dead486 : fits 6 pool486 = false :=
  replay_node (cs := [pool247,pool249,pool306,pool307,pool309,pool317,pool321]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead247, dead249, dead306, dead307, dead309, dead317, dead321])

def pool487 : List FTab := [63,4095,258048,266305,1065220,2130440,16523394]

set_option maxHeartbeats 0 in
theorem dead487 : fits 6 pool487 = false :=
  replay_node (cs := [pool247,pool250,pool310,pool311,pool312,pool318,pool322]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead247, dead250, dead310, dead311, dead312, dead318, dead322])

def pool488 : List FTab := [63,4095,258048,266305,1597830,2130440,16515072]

set_option maxHeartbeats 0 in
theorem dead488 : fits 6 pool488 = false :=
  replay_node (cs := [pool246,pool247,pool248,pool251,pool313,pool314,pool315,pool319,pool323]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead246, dead247, dead248, dead251, dead313, dead314, dead315, dead319, dead323])

def pool489 : List FTab := [63,4095,266305,532610,1065220,2355720,16515072]

set_option maxHeartbeats 0 in
theorem dead489 : fits 6 pool489 = false :=
  replay_node (cs := [pool248,pool324,pool325,pool326,pool327,pool328]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead248, dead324, dead325, dead326, dead327, dead328])

def pool490 : List FTab := [63,4095,520257,532610,1065220,2130440,16515072]

set_option maxHeartbeats 0 in
theorem dead490 : fits 6 pool490 = false :=
  replay_node (cs := [pool249,pool250,pool251,pool329,pool330,pool331,pool332,pool333]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead249, dead250, dead251, dead329, dead330, dead331, dead332, dead333])

def pool491 : List FTab := [63,258048,266176,266305,532610,1065220,2130440]

set_option maxHeartbeats 0 in
theorem dead491 : fits 6 pool491 = false :=
  replay_node (cs := [pool253,pool254,pool256,pool257]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead253, dead254, dead256, dead257])

def pool492 : List FTab := [63,258048,266305,1597830,2130440,4263888,16515072]

set_option maxHeartbeats 0 in
theorem dead492 : fits 6 pool492 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool493 : List FTab := [63,258048,266305,1597830,2130440,8523744,16515072]

set_option maxHeartbeats 0 in
theorem dead493 : fits 6 pool493 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool494 : List FTab := [63,262080,266305,532610,1065220,2130440,16519104]

set_option maxHeartbeats 0 in
theorem dead494 : fits 6 pool494 = false :=
  replay_node (cs := [pool255]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead255])

def pool495 : List FTab := [575,4032,258048,266305,532610,1065220,16515072]

set_option maxHeartbeats 0 in
theorem dead495 : fits 6 pool495 = false :=
  replay_node (cs := [pool258,pool259,pool260,pool261]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead258, dead259, dead260, dead261])

def pool496 : List FTab := [4032,258048,262207,266305,532610,1065220,2130440]

set_option maxHeartbeats 0 in
theorem dead496 : fits 6 pool496 = false :=
  replay_node (cs := [pool263,pool264,pool290,pool291]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead263, dead264, dead290, dead291])

def pool497 : List FTab := [4032,258048,266305,532610,1065279,2130495,16515072]

set_option maxHeartbeats 0 in
theorem dead497 : fits 6 pool497 = false :=
  replay_node (cs := [pool268,pool269,pool292,pool298]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead268, dead269, dead292, dead298])

def pool498 : List FTab := [4032,258048,266305,532671,1065220,2130495,16515072]

set_option maxHeartbeats 0 in
theorem dead498 : fits 6 pool498 = false :=
  replay_node (cs := [pool267,pool269,pool293,pool299]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead267, dead269, dead293, dead299])

def pool499 : List FTab := [4032,258048,266305,532671,1065279,2130440,16515072]

set_option maxHeartbeats 0 in
theorem dead499 : fits 6 pool499 = false :=
  replay_node (cs := [pool266,pool294,pool300]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead266, dead294, dead300])

def pool500 : List FTab := [4032,258048,266367,532610,1065220,2130440,16515135]

set_option maxHeartbeats 0 in
theorem dead500 : fits 6 pool500 = false :=
  replay_node (cs := [pool270,pool272,pool276,pool279,pool295,pool301]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead270, dead272, dead276, dead279, dead295, dead301])

def pool501 : List FTab := [4032,258048,266367,532610,1065220,2130495,16515072]

set_option maxHeartbeats 0 in
theorem dead501 : fits 6 pool501 = false :=
  replay_node (cs := [pool270,pool273,pool277,pool280]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead270, dead273, dead277, dead280])

def pool502 : List FTab := [4032,258048,266367,532610,1065279,2130440,16515072]

set_option maxHeartbeats 0 in
theorem dead502 : fits 6 pool502 = false :=
  replay_node (cs := [pool271,pool272,pool278,pool281,pool296,pool302]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead271, dead272, dead278, dead281, dead296, dead302])

def pool503 : List FTab := [4032,258048,266367,532671,1065220,2130440,16515072]

set_option maxHeartbeats 0 in
theorem dead503 : fits 6 pool503 = false :=
  replay_node (cs := [pool274,pool275,pool276,pool281,pool297,pool303]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead274, dead275, dead276, dead281, dead297, dead303])

def pool504 : List FTab := [4032,258111,266305,532610,1065220,2130440,16515135]

set_option maxHeartbeats 0 in
theorem dead504 : fits 6 pool504 = false :=
  replay_node (cs := [pool283,pool286,pool288,pool301]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead283, dead286, dead288, dead301])

def pool505 : List FTab := [4032,258111,266305,532610,1065279,2130440,16515072]

set_option maxHeartbeats 0 in
theorem dead505 : fits 6 pool505 = false :=
  replay_node (cs := [pool282,pool283,pool287,pool289,pool292,pool302]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead282, dead283, dead287, dead289, dead292, dead302])

def pool506 : List FTab := [4032,258111,266305,532671,1065220,2130440,16515072]

set_option maxHeartbeats 0 in
theorem dead506 : fits 6 pool506 = false :=
  replay_node (cs := [pool284,pool285,pool286,pool289,pool293,pool303]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead284, dead285, dead286, dead289, dead293, dead303])

def pool507 : List FTab := [4095,258048,266305,532610,1065220,2130440,16515135]

set_option maxHeartbeats 0 in
theorem dead507 : fits 6 pool507 = false :=
  replay_node (cs := [pool304,pool306,pool310,pool313,pool324,pool329]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead304, dead306, dead310, dead313, dead324, dead329])

def pool508 : List FTab := [4095,258048,266305,532610,1065220,2130495,16515072]

set_option maxHeartbeats 0 in
theorem dead508 : fits 6 pool508 = false :=
  replay_node (cs := [pool304,pool307,pool311,pool314,pool325,pool330]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead304, dead307, dead311, dead314, dead325, dead330])

def pool509 : List FTab := [4095,258048,266305,532610,1065279,2130440,16515072]

set_option maxHeartbeats 0 in
theorem dead509 : fits 6 pool509 = false :=
  replay_node (cs := [pool305,pool306,pool312,pool315,pool326,pool331]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead305, dead306, dead312, dead315, dead326, dead331])

def pool510 : List FTab := [4095,258048,266305,532671,1065220,2130440,16515072]

set_option maxHeartbeats 0 in
theorem dead510 : fits 6 pool510 = false :=
  replay_node (cs := [pool308,pool309,pool310,pool315,pool327,pool332]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead308, dead309, dead310, dead315, dead327, dead332])

def pool511 : List FTab := [4095,258048,266367,532610,1065220,2130440,16515072]

set_option maxHeartbeats 0 in
theorem dead511 : fits 6 pool511 = false :=
  replay_node (cs := [pool316,pool317,pool318,pool319,pool328,pool333]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead316, dead317, dead318, dead319, dead328, dead333])

def pool512 : List FTab := [4095,258111,266305,532610,1065220,2130440,16515072]

set_option maxHeartbeats 0 in
theorem dead512 : fits 6 pool512 = false :=
  replay_node (cs := [pool320,pool321,pool322,pool323,pool325,pool333]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead320, dead321, dead322, dead323, dead325, dead333])

def pool513 : List FTab := [0,63,4032,258048,266305,532610,1065220,16548360]

set_option maxHeartbeats 0 in
theorem dead513 : fits 7 pool513 = false :=
  replay_node (cs := [pool334]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead334])

def pool514 : List FTab := [0,63,4032,258048,266305,532610,2130440,16531716]

set_option maxHeartbeats 0 in
theorem dead514 : fits 7 pool514 = false :=
  replay_node (cs := [pool335,pool337]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead335, dead337])

def pool515 : List FTab := [0,63,4032,258048,266305,1065220,2130440,16523394]

set_option maxHeartbeats 0 in
theorem dead515 : fits 7 pool515 = false :=
  replay_node (cs := [pool335,pool338]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead335, dead338])

def pool516 : List FTab := [0,63,4032,258048,266305,1597830,2130440,16515072]

set_option maxHeartbeats 0 in
theorem dead516 : fits 7 pool516 = false :=
  replay_node (cs := [pool334,pool335,pool336,pool339]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead334, dead335, dead336, dead339])

def pool517 : List FTab := [0,63,4032,266305,532610,1065220,2355720,16515072]

set_option maxHeartbeats 0 in
theorem dead517 : fits 7 pool517 = false :=
  replay_node (cs := [pool336]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead336])

def pool518 : List FTab := [0,63,4032,520257,532610,1065220,2130440,16515072]

set_option maxHeartbeats 0 in
theorem dead518 : fits 7 pool518 = false :=
  replay_node (cs := [pool337,pool338,pool339]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead337, dead338, dead339])

def pool519 : List FTab := [63,512,4032,258048,266305,532610,1065220,16515072]

set_option maxHeartbeats 0 in
theorem dead519 : fits 7 pool519 = false :=
  replay_node (cs := [pool340,pool341,pool342,pool343,pool349,pool354,pool368,pool413,pool421,pool495]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead340, dead341, dead342, dead343, dead349, dead354, dead368, dead413, dead421, dead495])

def pool520 : List FTab := [63,4032,258048,262144,266305,532610,1065220,2130440]

set_option maxHeartbeats 0 in
theorem dead520 : fits 7 pool520 = false :=
  replay_node (cs := [pool345,pool346,pool348,pool355,pool369,pool426,pool427,pool491,pool496]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead345, dead346, dead348, dead355, dead369, dead426, dead427, dead491, dead496])

def pool521 : List FTab := [63,4032,258048,266305,532610,1065220,2130440,16515135]

set_option maxHeartbeats 0 in
theorem dead521 : fits 7 pool521 = false :=
  replay_node (cs := [pool350,pool357,pool371,pool381,pool432,pool455,pool500,pool504,pool507]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead350, dead357, dead371, dead381, dead432, dead455, dead500, dead504, dead507])

def pool522 : List FTab := [63,4032,258048,266305,532610,1065220,2130440,16519104]

set_option maxHeartbeats 0 in
theorem dead522 : fits 7 pool522 = false :=
  replay_node (cs := [pool347,pool382,pool433,pool456,pool494]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead347, dead382, dead433, dead456, dead494])

def pool523 : List FTab := [63,4032,258048,266305,532610,1065220,2130440,16523394]

set_option maxHeartbeats 0 in
theorem dead523 : fits 7 pool523 = false :=
  replay_node (cs := [pool351,pool358,pool376,pool383,pool434,pool457]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead351, dead358, dead376, dead383, dead434, dead457])

def pool524 : List FTab := [63,4032,258048,266305,532610,1065220,2130440,16531716]

set_option maxHeartbeats 0 in
theorem dead524 : fits 7 pool524 = false :=
  replay_node (cs := [pool352,pool363,pool372,pool384,pool435,pool458]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead352, dead363, dead372, dead384, dead435, dead458])

def pool525 : List FTab := [63,4032,258048,266305,532610,1065220,2130440,16548360]

set_option maxHeartbeats 0 in
theorem dead525 : fits 7 pool525 = false :=
  replay_node (cs := [pool386,pool436]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead386, dead436])

def pool526 : List FTab := [63,4032,258048,266305,532610,1065220,2130440,16581648]

set_option maxHeartbeats 0 in
theorem dead526 : fits 7 pool526 = false :=
  replay_node (cs := [pool387,pool437]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead387, dead437])

def pool527 : List FTab := [63,4032,258048,266305,532610,1065220,2130440,16648224]

set_option maxHeartbeats 0 in
theorem dead527 : fits 7 pool527 = false :=
  replay_node (cs := [pool388,pool438]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead388, dead438])

def pool528 : List FTab := [63,4032,258048,266305,532610,1065220,2130495,16515072]

set_option maxHeartbeats 0 in
theorem dead528 : fits 7 pool528 = false :=
  replay_node (cs := [pool350,pool359,pool373,pool389,pool439,pool459,pool497,pool498,pool501,pool508]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead350, dead359, dead373, dead389, dead439, dead459, dead497, dead498, dead501, dead508])

def pool529 : List FTab := [63,4032,258048,266305,532610,1065220,2355720,16515072]

set_option maxHeartbeats 0 in
theorem dead529 : fits 7 pool529 = false :=
  replay_node (cs := [pool360,pool374,pool390,pool460]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead360, dead374, dead390, dead460])

def pool530 : List FTab := [63,4032,258048,266305,532610,1065220,2396745,16515072]

set_option maxHeartbeats 0 in
theorem dead530 : fits 7 pool530 = false :=
  replay_node (cs := [pool346,pool361,pool375,pool391,pool440,pool461]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead346, dead361, dead375, dead391, dead440, dead461])

def pool531 : List FTab := [63,4032,258048,266305,532610,1065220,2663050,16515072]

set_option maxHeartbeats 0 in
theorem dead531 : fits 7 pool531 = false :=
  replay_node (cs := [pool351,pool362,pool376,pool392,pool463]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead351, dead362, dead376, dead392, dead463])

def pool532 : List FTab := [63,4032,258048,266305,532610,1065220,3195660,16515072]

set_option maxHeartbeats 0 in
theorem dead532 : fits 7 pool532 = false :=
  replay_node (cs := [pool352,pool363,pool377,pool393,pool464]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead352, dead363, dead377, dead393, dead464])

def pool533 : List FTab := [63,4032,258048,266305,532610,1065220,4260880,16548360]

set_option maxHeartbeats 0 in
theorem dead533 : fits 7 pool533 = false :=
  replay_node (cs := [pool395,pool441]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead395, dead441])

def pool534 : List FTab := [63,4032,258048,266305,532610,1065220,8521760,16548360]

set_option maxHeartbeats 0 in
theorem dead534 : fits 7 pool534 = false :=
  replay_node (cs := [pool396,pool442]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead396, dead442])

def pool535 : List FTab := [63,4032,258048,266305,532610,1065220,16515072,16548360]

set_option maxHeartbeats 0 in
theorem dead535 : fits 7 pool535 = false :=
  replay_node (cs := [pool364,pool378,pool397,pool465]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead364, dead378, dead397, dead465])

def pool536 : List FTab := [63,4032,258048,266305,532610,1065220,16548360]

set_option maxHeartbeats 0 in
theorem dead536 : fits 7 pool536 = false :=
  replay_node (cs := [pool350,pool351,pool352,pool353,pool356,pool366,pool370,pool398,pool409,pool417,pool422,pool428,pool485]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead350, dead351, dead352, dead353, dead356, dead366, dead370, dead398, dead409, dead417, dead422, dead428, dead485])

def pool537 : List FTab := [63,4032,258048,266305,532610,1065220,16548360,16777215]

set_option maxHeartbeats 0 in
theorem dead537 : fits 7 pool537 = false :=
  replay_node (cs := [pool399]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead399])

def pool538 : List FTab := [63,4032,258048,266305,532610,1065279,2130440,16515072]

set_option maxHeartbeats 0 in
theorem dead538 : fits 7 pool538 = false :=
  replay_node (cs := [pool353,pool357,pool380,pool400,pool443,pool466,pool497,pool499,pool502,pool505,pool509]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead353, dead357, dead380, dead400, dead443, dead466, dead497, dead499, dead502, dead505, dead509])

def pool539 : List FTab := [63,4032,258048,266305,532610,1597830,2130440,16515072]

set_option maxHeartbeats 0 in
theorem dead539 : fits 7 pool539 = false :=
  replay_node (cs := [pool356,pool358,pool383,pool392,pool444,pool467]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead356, dead358, dead383, dead392, dead444, dead467])

def pool540 : List FTab := [63,4032,258048,266305,532610,2130440,4260880,16531716]

set_option maxHeartbeats 0 in
theorem dead540 : fits 7 pool540 = false :=
  replay_node (cs := [pool401,pool468]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead401, dead468])

def pool541 : List FTab := [63,4032,258048,266305,532610,2130440,8521760,16531716]

set_option maxHeartbeats 0 in
theorem dead541 : fits 7 pool541 = false :=
  replay_node (cs := [pool402,pool469]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead402, dead469])

def pool542 : List FTab := [63,4032,258048,266305,532610,2130440,16515072,16531716]

set_option maxHeartbeats 0 in
theorem dead542 : fits 7 pool542 = false :=
  replay_node (cs := [pool364,pool403,pool404,pool470]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead364, dead403, dead404, dead470])

def pool543 : List FTab := [63,4032,258048,266305,532610,2130440,16531716]

set_option maxHeartbeats 0 in
theorem dead543 : fits 7 pool543 = false :=
  replay_node (cs := [pool340,pool357,pool358,pool359,pool360,pool361,pool362,pool365,pool367,pool406,pool407,pool410,pool414,pool418,pool423,pool429,pool471,pool486]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead340, dead357, dead358, dead359, dead360, dead361, dead362, dead365, dead367, dead406, dead407, dead410, dead414, dead418, dead423, dead429, dead471, dead486])

def pool544 : List FTab := [63,4032,258048,266305,532610,2130440,16531716,16777215]

set_option maxHeartbeats 0 in
theorem dead544 : fits 7 pool544 = false :=
  replay_node (cs := [pool408,pool472]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead408, dead472])

def pool545 : List FTab := [63,4032,258048,266305,532671,1065220,2130440,16515072]

set_option maxHeartbeats 0 in
theorem dead545 : fits 7 pool545 = false :=
  replay_node (cs := [pool366,pool367,pool371,pool400,pool445,pool473,pool498,pool499,pool503,pool506,pool510]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead366, dead367, dead371, dead400, dead445, dead473, dead498, dead499, dead503, dead506, dead510])

def pool546 : List FTab := [63,4032,258048,266305,1065220,1597830,2130440,16515072]

set_option maxHeartbeats 0 in
theorem dead546 : fits 7 pool546 = false :=
  replay_node (cs := [pool370,pool372,pool384,pool393,pool446,pool474]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead370, dead372, dead384, dead393, dead446, dead474])

def pool547 : List FTab := [63,4032,258048,266305,1065220,2130440,4260880,16523394]

set_option maxHeartbeats 0 in
theorem dead547 : fits 7 pool547 = false :=
  replay_node (cs := [pool401,pool475]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead401, dead475])

def pool548 : List FTab := [63,4032,258048,266305,1065220,2130440,8521760,16523394]

set_option maxHeartbeats 0 in
theorem dead548 : fits 7 pool548 = false :=
  replay_node (cs := [pool402,pool476]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead402, dead476])

def pool549 : List FTab := [63,4032,258048,266305,1065220,2130440,16515072,16523394]

set_option maxHeartbeats 0 in
theorem dead549 : fits 7 pool549 = false :=
  replay_node (cs := [pool378,pool403,pool404,pool477]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead378, dead403, dead404, dead477])

def pool550 : List FTab := [63,4032,258048,266305,1065220,2130440,16523394]

set_option maxHeartbeats 0 in
theorem dead550 : fits 7 pool550 = false :=
  replay_node (cs := [pool341,pool371,pool372,pool373,pool374,pool375,pool377,pool379,pool380,pool405,pool407,pool411,pool415,pool419,pool424,pool430,pool478,pool487]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead341, dead371, dead372, dead373, dead374, dead375, dead377, dead379, dead380, dead405, dead407, dead411, dead415, dead419, dead424, dead430, dead478, dead487])

def pool551 : List FTab := [63,4032,258048,266305,1065220,2130440,16523394,16777215]

set_option maxHeartbeats 0 in
theorem dead551 : fits 7 pool551 = false :=
  replay_node (cs := [pool408,pool479]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead408, dead479])

def pool552 : List FTab := [63,4032,258048,266305,1597830,2130440,4260880,16515072]

set_option maxHeartbeats 0 in
theorem dead552 : fits 7 pool552 = false :=
  replay_node (cs := [pool387,pool395,pool401,pool448,pool450,pool480,pool492]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead387, dead395, dead401, dead448, dead450, dead480, dead492])

def pool553 : List FTab := [63,4032,258048,266305,1597830,2130440,8521760,16515072]

set_option maxHeartbeats 0 in
theorem dead553 : fits 7 pool553 = false :=
  replay_node (cs := [pool388,pool396,pool402,pool449,pool451,pool481,pool493]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead388, dead396, dead402, dead449, dead451, dead481, dead493])

def pool554 : List FTab := [63,4032,258048,266305,1597830,2130440,16515072]

set_option maxHeartbeats 0 in
theorem dead554 : fits 7 pool554 = false :=
  replay_node (cs := [pool342,pool344,pool345,pool381,pool382,pool385,pool386,pool389,pool390,pool391,pool394,pool397,pool398,pool400,pool403,pool407,pool412,pool416,pool420,pool425,pool431,pool447,pool452,pool482,pool488]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead342, dead344, dead345, dead381, dead382, dead385, dead386, dead389, dead390, dead391, dead394, dead397, dead398, dead400, dead403, dead407, dead412, dead416, dead420, dead425, dead431, dead447, dead452, dead482, dead488])

def pool555 : List FTab := [63,4032,258048,266305,1597830,2130440,16515072,16777215]

set_option maxHeartbeats 0 in
theorem dead555 : fits 7 pool555 = false :=
  replay_node (cs := [pool399,pool408,pool453,pool483]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead399, dead408, dead453, dead483])

def pool556 : List FTab := [63,4032,258048,266367,532610,1065220,2130440,16515072]

set_option maxHeartbeats 0 in
theorem dead556 : fits 7 pool556 = false :=
  replay_node (cs := [pool409,pool410,pool411,pool412,pool454,pool484,pool500,pool501,pool502,pool503,pool511]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead409, dead410, dead411, dead412, dead454, dead484, dead500, dead501, dead502, dead503, dead511])

def pool557 : List FTab := [63,4032,258048,520257,532610,1065220,2130440,16515072]

set_option maxHeartbeats 0 in
theorem dead557 : fits 7 pool557 = false :=
  replay_node (cs := [pool414,pool415,pool416,pool460]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead414, dead415, dead416, dead460])

def pool558 : List FTab := [63,4032,258111,266305,532610,1065220,2130440,16515072]

set_option maxHeartbeats 0 in
theorem dead558 : fits 7 pool558 = false :=
  replay_node (cs := [pool417,pool418,pool419,pool420,pool439,pool484,pool504,pool505,pool506,pool512]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead417, dead418, dead419, dead420, dead439, dead484, dead504, dead505, dead506, dead512])

def pool559 : List FTab := [63,4032,262080,266305,532610,1065220,2130440,16515072]

set_option maxHeartbeats 0 in
theorem dead559 : fits 7 pool559 = false :=
  replay_node (cs := [pool422,pool423,pool424,pool425,pool494]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead422, dead423, dead424, dead425, dead494])

def pool560 : List FTab := [63,4032,266305,520257,532610,1065220,2130440,16515072]

set_option maxHeartbeats 0 in
theorem dead560 : fits 7 pool560 = false :=
  replay_node (cs := [pool427,pool428,pool429,pool430,pool431,pool440,pool461]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead427, dead428, dead429, dead430, dead431, dead440, dead461])

def pool561 : List FTab := [63,4032,266305,532610,1065220,2130440,2355720,16515072]

set_option maxHeartbeats 0 in
theorem dead561 : fits 7 pool561 = false :=
  replay_node (cs := [pool436,pool447]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead436, dead447])

def pool562 : List FTab := [63,4032,266305,532610,1065220,2130440,4453392,16515072]

set_option maxHeartbeats 0 in
theorem dead562 : fits 7 pool562 = false :=
  replay_node (cs := [pool441,pool448]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead441, dead448])

def pool563 : List FTab := [63,4032,266305,532610,1065220,2130440,8648736,16515072]

set_option maxHeartbeats 0 in
theorem dead563 : fits 7 pool563 = false :=
  replay_node (cs := [pool442,pool449]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead442, dead449])

def pool564 : List FTab := [63,4032,266305,532610,1065220,2355720,4260880,16515072]

set_option maxHeartbeats 0 in
theorem dead564 : fits 7 pool564 = false :=
  replay_node (cs := [pool437,pool450]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead437, dead450])

def pool565 : List FTab := [63,4032,266305,532610,1065220,2355720,8521760,16515072]

set_option maxHeartbeats 0 in
theorem dead565 : fits 7 pool565 = false :=
  replay_node (cs := [pool438,pool451]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead438, dead451])

def pool566 : List FTab := [63,4032,266305,532610,1065220,2355720,16515072]

set_option maxHeartbeats 0 in
theorem dead566 : fits 7 pool566 = false :=
  replay_node (cs := [pool426,pool432,pool433,pool434,pool435,pool439,pool440,pool443,pool444,pool445,pool446,pool452,pool454,pool489]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead426, dead432, dead433, dead434, dead435, dead439, dead440, dead443, dead444, dead445, dead446, dead452, dead454, dead489])

def pool567 : List FTab := [63,4032,266305,532610,1065220,2355720,16515072,16777215]

set_option maxHeartbeats 0 in
theorem dead567 : fits 7 pool567 = false :=
  replay_node (cs := [pool453]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead453])

def pool568 : List FTab := [63,4032,520257,532610,1065220,2130440,4260880,16515072]

set_option maxHeartbeats 0 in
theorem dead568 : fits 7 pool568 = false :=
  replay_node (cs := [pool468,pool475,pool480]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead468, dead475, dead480])

def pool569 : List FTab := [63,4032,520257,532610,1065220,2130440,8521760,16515072]

set_option maxHeartbeats 0 in
theorem dead569 : fits 7 pool569 = false :=
  replay_node (cs := [pool469,pool476,pool481]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead469, dead476, dead481])

def pool570 : List FTab := [63,4032,520257,532610,1065220,2130440,16515072]

set_option maxHeartbeats 0 in
theorem dead570 : fits 7 pool570 = false :=
  replay_node (cs := [pool343,pool427,pool455,pool456,pool457,pool458,pool459,pool462,pool463,pool464,pool465,pool466,pool467,pool470,pool471,pool473,pool474,pool477,pool478,pool482,pool484,pool490]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead343, dead427, dead455, dead456, dead457, dead458, dead459, dead462, dead463, dead464, dead465, dead466, dead467, dead470, dead471, dead473, dead474, dead477, dead478, dead482, dead484, dead490])

def pool571 : List FTab := [63,4032,520257,532610,1065220,2130440,16515072,16777215]

set_option maxHeartbeats 0 in
theorem dead571 : fits 7 pool571 = false :=
  replay_node (cs := [pool472,pool479,pool483]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead472, dead479, dead483])

def pool572 : List FTab := [63,4095,258048,266305,532610,1065220,2130440,16515072]

set_option maxHeartbeats 0 in
theorem dead572 : fits 7 pool572 = false :=
  replay_node (cs := [pool485,pool486,pool487,pool488,pool489,pool490,pool507,pool508,pool509,pool510,pool511,pool512]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead485, dead486, dead487, dead488, dead489, dead490, dead507, dead508, dead509, dead510, dead511, dead512])

def pool573 : List FTab := [63,258048,266305,532610,1065220,2130440,4263888,16515072]

set_option maxHeartbeats 0 in
theorem dead573 : fits 7 pool573 = false :=
  replay_node (cs := [pool492]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead492])

def pool574 : List FTab := [63,258048,266305,532610,1065220,2130440,8523744,16515072]

set_option maxHeartbeats 0 in
theorem dead574 : fits 7 pool574 = false :=
  replay_node (cs := [pool493]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead493])

def pool575 : List FTab := [0,63,4032,258048,266305,532610,1065220,2130440,16515072]

set_option maxHeartbeats 0 in
theorem dead575 : fits 8 pool575 = false :=
  replay_node (cs := [pool513,pool514,pool515,pool516,pool517,pool518]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead513, dead514, dead515, dead516, dead517, dead518])

def pool576 : List FTab := [63,4032,258048,266305,532610,1065220,2130440,4260880,16515072]

set_option maxHeartbeats 0 in
theorem dead576 : fits 8 pool576 = false :=
  replay_node (cs := [pool526,pool533,pool540,pool547,pool552,pool562,pool564,pool568,pool573]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead526, dead533, dead540, dead547, dead552, dead562, dead564, dead568, dead573])

def pool577 : List FTab := [63,4032,258048,266305,532610,1065220,2130440,8521760,16515072]

set_option maxHeartbeats 0 in
theorem dead577 : fits 8 pool577 = false :=
  replay_node (cs := [pool527,pool534,pool541,pool548,pool553,pool563,pool565,pool569,pool574]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead527, dead534, dead541, dead548, dead553, dead563, dead565, dead569, dead574])

def pool578 : List FTab := [63,4032,258048,266305,532610,1065220,2130440,16515072]

set_option maxHeartbeats 0 in
theorem dead578 : fits 8 pool578 = false :=
  replay_node (cs := [pool519,pool520,pool521,pool522,pool523,pool524,pool525,pool528,pool529,pool530,pool531,pool532,pool535,pool536,pool538,pool539,pool542,pool543,pool545,pool546,pool549,pool550,pool554,pool556,pool557,pool558,pool559,pool560,pool561,pool566,pool570,pool572]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead519, dead520, dead521, dead522, dead523, dead524, dead525, dead528, dead529, dead530, dead531, dead532, dead535, dead536, dead538, dead539, dead542, dead543, dead545, dead546, dead549, dead550, dead554, dead556, dead557, dead558, dead559, dead560, dead561, dead566, dead570, dead572])

def pool579 : List FTab := [63,4032,258048,266305,532610,1065220,2130440,16515072,16777215]

set_option maxHeartbeats 0 in
theorem dead579 : fits 8 pool579 = false :=
  replay_node (cs := [pool537,pool544,pool551,pool555,pool567,pool571]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead537, dead544, dead551, dead555, dead567, dead571])

theorem certRootsDead : ∀ xs ∈ rootLists, fits 8 xs = false := by
  change ∀ xs ∈ [pool575,pool576,pool577,pool578,pool579], fits 8 xs = false
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies,
    implies_true, and_true, dead575, dead576, dead577, dead578, dead579]

theorem obstruction : ¬ PEqualNP.Represents.RepSizeAtMost
    (fun (u : Fin 4) (v : Fin 6) => (287743 : Nat).testBit (6*u.val + v.val)) 8 := by
  intro h
  obtain ⟨A,sub,hl⟩ := exact_to_live h
  obtain ⟨xs,hxs,nd,he⟩ := possible_roots sub hl
  have hit := live_runs (fun _ _ h => live_fsep h)
    (fun _ _ _ _ _ _ hn ha hd hf hnxt => fstep_complete hn ha hd hf hnxt)
    8 8 xs (he ▸ hl) nd (by decide)
  exact Bool.noConfusion ((certRootsDead xs hxs).symm.trans hit)

end PEqualNP.Outside.L_meta_54208_not

theorem PEqualNP.Outside.L_meta_54208_not : ¬ (PEqualNP.Represents.RepSizeAtMost (fun (u : Fin 4) (v : Fin 6) => (287743 : ℕ).testBit (6 * u.val + v.val)) 8) :=
  PEqualNP.Outside.L_meta_54208_not.obstruction
