import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_54295_not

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
    (fun (u : Fin 4) (v : Fin 6) => (808639 : Nat).testBit (6*u.val + v.val)) 9) :
    ∃ n ≤ 9, path n pins 808639 := by
  obtain ⟨C, hmono, hsize, hrep⟩ := h
  refine ⟨C.gates.length, hsize, simulation C.gates pins C.output 808639 hmono ?_⟩
  intro k
  rw [pins_bits]
  exact (hrep (row k) (col k)).trans (by
    have aux : ∀ q : Fin 24,
        (808639 : Nat).testBit (6 * (row q).val + (col q).val) = outBit q 808639 := by decide
    exact aux k)

def live : Nat → Finset Table → Prop
  | 0, A => A = {808639}
  | k+1, A => live k A ∨ ∃ l r : Table, ∃ o : Bool, ∃ keep : Finset Table,
      A = insert l (insert r keep) ∧ l ≠ r ∧ con o l r ∉ A ∧ live k (insert (con o l r) keep)

def avail (s : List Table) : Finset Table := insert 0 (insert (BitVec.allOnes 24) s.toFinset)

theorem mem_avail {s : List Table} {x : Table} : x ∈ avail s ↔ legal s x := by
  simp [avail, legal, or_comm, or_assoc, or_left_comm]

theorem avail_snoc (s : List Table) (x : Table) : avail (s ++ [x]) = insert x (avail s) := by
  ext z
  simp [avail, or_assoc, or_left_comm, or_comm]

theorem backward_live (k : Nat) (s : List Table) (h : path k s 808639) :
    ∃ A ⊆ avail s, live k A := by
  induction k generalizing s with
  | zero => exact ⟨{808639}, Finset.singleton_subset_iff.mpr (mem_avail.mpr h), rfl⟩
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
  | zero => change A = {808639} at h; simp [h]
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
    (fun (u : Fin 4) (v : Fin 6) => (808639 : Nat).testBit (6*u.val + v.val)) 9) :
    ∃ A ⊆ avail pins, live 9 A := by
  obtain ⟨n,hle,hp⟩ := to_paths h
  obtain ⟨A,hA,ha⟩ := backward_live n pins hp
  refine ⟨A,hA,?_⟩
  suffices ∀ m, n ≤ m → live m A from this 9 hle
  intro m hn
  induction hn with
  | refl => exact ha
  | step _ ih => exact Or.inl ih

abbrev FTab := BitVec 24

def ftarget : FTab := 808639
def fbase : List FTab :=
  [0, 16777215, 63, 4032, 258048, 16515072, 266305, 532610, 1065220,
    2130440, 4260880, 8521760]

def fgate (o : Bool) (a b : FTab) : FTab := if o then a ||| b else a &&& b

def fpos : List Nat := [0, 1, 2, 3, 4, 5, 7, 9, 10, 12, 14, 18, 19]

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
    (hA : ∀ x ∈ A, outBit p x ≤ outBit q x) : outBit p 808639 ≤ outBit q 808639 := by
  induction k generalizing A with
  | zero =>
    change A = {808639} at h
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
    Separates A 808639 := by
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

theorem fsep_iff (xs : List Table) : fsep xs = true ↔ Separates xs.toFinset 808639 := by
  have pSpec : ∀ p : Fin 24, p.val ∈ fpos ↔ outBit p 808639 = true := by decide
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
    have h0 : xs.toFinset = {808639} := h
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

def mustList : List Table := [63,4032,258048,266305,532610,1065220,2130440,4260880,16515072]

def witnesses : List (Table × Fin 24 × Fin 24) := [(63, 0, 6), (4032, 7, 13), (258048, 12, 6), (266305, 12, 13), (532610, 7, 6), (1065220, 14, 13), (2130440, 9, 6), (4260880, 10, 6), (16515072, 18, 6)]

def rootLists : List (List Table) :=
  [[0,63,4032,258048,266305,532610,1065220,2130440,4260880,16515072],[63,4032,258048,266305,532610,1065220,2130440,4260880,8521760,16515072],[63,4032,258048,266305,532610,1065220,2130440,4260880,16515072],[63,4032,258048,266305,532610,1065220,2130440,4260880,16515072,16777215]]

theorem forced_root {A : Finset Table} (sub : A ⊆ avail pins) (hl : live 9 A) :
    mustList.toFinset ⊆ A := by
  have check : witnesses.all (fun v => outBit v.2.1 808639 && !outBit v.2.2 808639 &&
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

theorem possible_roots {A : Finset Table} (sub : A ⊆ avail pins) (hl : live 9 A) :
    ∃ xs ∈ rootLists, xs.Nodup ∧ xs.toFinset = A := by
  let M := mustList.toFinset
  have hM : M ⊆ A := forced_root sub hl
  by_cases he : A ⊆ M
  · have e := Finset.Subset.antisymm hM he
    exact e ▸ ⟨mustList, by decide, by decide, rfl⟩
  · obtain ⟨x,hx,hxm⟩ := Finset.not_subset.mp he
    have hA : insert x M ⊆ A := Finset.insert_subset hx hM
    have hcard : M.card = 9 := by decide
    have hAc := live_card 9 A hl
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

-- 4x6 mask 808639, budget 9.
example : ftarget = (808639 : FTab) := by decide
example : fpos = [0,1,2,3,4,5,7,9,10,12,14,18,19] := by decide

def pool0 : List FTab := [1727,266305,782466,16531716]

set_option maxHeartbeats 0 in
theorem dead0 : fits 3 pool0 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool1 : List FTab := [18111,266305,782466,16515072]

set_option maxHeartbeats 0 in
theorem dead1 : fits 3 pool1 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool2 : List FTab := [20543,270273,532610,16614936]

set_option maxHeartbeats 0 in
theorem dead2 : fits 3 pool2 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool3 : List FTab := [21055,270273,532610,16581648]

set_option maxHeartbeats 0 in
theorem dead3 : fits 3 pool3 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool4 : List FTab := [21567,270273,532610,16548360]

set_option maxHeartbeats 0 in
theorem dead4 : fits 3 pool4 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool5 : List FTab := [22079,270273,532610,16515072]

set_option maxHeartbeats 0 in
theorem dead5 : fits 3 pool5 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool6 : List FTab := [63,1664,266305,782466,16531716]

set_option maxHeartbeats 0 in
theorem dead6 : fits 4 pool6 = false :=
  replay_node (cs := [pool0]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead0])

def pool7 : List FTab := [63,4032,266305,784002,16531716]

set_option maxHeartbeats 0 in
theorem dead7 : fits 4 pool7 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool8 : List FTab := [63,18048,266305,782466,16515072]

set_option maxHeartbeats 0 in
theorem dead8 : fits 4 pool8 = false :=
  replay_node (cs := [pool1]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead1])

def pool9 : List FTab := [63,20480,270273,532610,16614936]

set_option maxHeartbeats 0 in
theorem dead9 : fits 4 pool9 = false :=
  replay_node (cs := [pool2]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead2])

def pool10 : List FTab := [63,20992,270273,532610,16581648]

set_option maxHeartbeats 0 in
theorem dead10 : fits 4 pool10 = false :=
  replay_node (cs := [pool3]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead3])

def pool11 : List FTab := [63,21504,270273,532610,16548360]

set_option maxHeartbeats 0 in
theorem dead11 : fits 4 pool11 = false :=
  replay_node (cs := [pool4]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead4])

def pool12 : List FTab := [63,22016,270273,532610,16515072]

set_option maxHeartbeats 0 in
theorem dead12 : fits 4 pool12 = false :=
  replay_node (cs := [pool5]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead5])

def pool13 : List FTab := [63,258048,286657,532610,16614936]

set_option maxHeartbeats 0 in
theorem dead13 : fits 4 pool13 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool14 : List FTab := [63,266305,784002,1068996,16515072]

set_option maxHeartbeats 0 in
theorem dead14 : fits 4 pool14 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool15 : List FTab := [63,270273,782466,1065220,16516608]

set_option maxHeartbeats 0 in
theorem dead15 : fits 4 pool15 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool16 : List FTab := [63,270273,782466,6391320,16531456]

set_option maxHeartbeats 0 in
theorem dead16 : fits 4 pool16 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool17 : List FTab := [63,270273,782466,16531716,16614936]

set_option maxHeartbeats 0 in
theorem dead17 : fits 4 pool17 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool18 : List FTab := [63,270273,784002,1065220,16515072]

set_option maxHeartbeats 0 in
theorem dead18 : fits 4 pool18 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool19 : List FTab := [63,286657,532610,2355720,16581648]

set_option maxHeartbeats 0 in
theorem dead19 : fits 4 pool19 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool20 : List FTab := [63,286657,532610,4453392,16548360]

set_option maxHeartbeats 0 in
theorem dead20 : fits 4 pool20 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool21 : List FTab := [63,286657,532610,6551064,16515072]

set_option maxHeartbeats 0 in
theorem dead21 : fits 4 pool21 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool22 : List FTab := [63,286657,782466,6391320,16515072]

set_option maxHeartbeats 0 in
theorem dead22 : fits 4 pool22 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool23 : List FTab := [1599,4032,266305,782466,16531716]

set_option maxHeartbeats 0 in
theorem dead23 : fits 4 pool23 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool24 : List FTab := [1599,266305,782466,1068996,16515072]

set_option maxHeartbeats 0 in
theorem dead24 : fits 4 pool24 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool25 : List FTab := [1599,270273,782466,1065220,16515072]

set_option maxHeartbeats 0 in
theorem dead25 : fits 4 pool25 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool26 : List FTab := [1727,258048,266305,532610,16531716]

set_option maxHeartbeats 0 in
theorem dead26 : fits 4 pool26 = false :=
  replay_node (cs := [pool0]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead0])

def pool27 : List FTab := [1727,266305,782466,1065220,16515072]

set_option maxHeartbeats 0 in
theorem dead27 : fits 4 pool27 = false :=
  replay_node (cs := [pool0]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead0])

def pool28 : List FTab := [4032,20543,266305,532610,16614936]

set_option maxHeartbeats 0 in
theorem dead28 : fits 4 pool28 = false :=
  replay_node (cs := [pool2]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead2])

def pool29 : List FTab := [4032,266305,782527,6391320,16531775]

set_option maxHeartbeats 0 in
theorem dead29 : fits 4 pool29 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool30 : List FTab := [4032,266367,782466,6391320,16531775]

set_option maxHeartbeats 0 in
theorem dead30 : fits 4 pool30 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool31 : List FTab := [4032,266367,782466,6391359,16531716]

set_option maxHeartbeats 0 in
theorem dead31 : fits 4 pool31 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool32 : List FTab := [4032,266367,782527,6391320,16531716]

set_option maxHeartbeats 0 in
theorem dead32 : fits 4 pool32 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool33 : List FTab := [4095,266305,782466,6391359,16531716]

set_option maxHeartbeats 0 in
theorem dead33 : fits 4 pool33 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool34 : List FTab := [4095,266305,782527,6391320,16531716]

set_option maxHeartbeats 0 in
theorem dead34 : fits 4 pool34 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool35 : List FTab := [16447,258048,270273,532610,16614936]

set_option maxHeartbeats 0 in
theorem dead35 : fits 4 pool35 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool36 : List FTab := [16447,270273,532610,2355720,16581648]

set_option maxHeartbeats 0 in
theorem dead36 : fits 4 pool36 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool37 : List FTab := [16447,270273,532610,4453392,16548360]

set_option maxHeartbeats 0 in
theorem dead37 : fits 4 pool37 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool38 : List FTab := [16447,270273,532610,6551064,16515072]

set_option maxHeartbeats 0 in
theorem dead38 : fits 4 pool38 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool39 : List FTab := [16447,270273,782466,6391320,16515072]

set_option maxHeartbeats 0 in
theorem dead39 : fits 4 pool39 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool40 : List FTab := [20543,270273,532610,2130440,16581648]

set_option maxHeartbeats 0 in
theorem dead40 : fits 4 pool40 = false :=
  replay_node (cs := [pool2]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead2])

def pool41 : List FTab := [20543,270273,532610,4260880,16548360]

set_option maxHeartbeats 0 in
theorem dead41 : fits 4 pool41 = false :=
  replay_node (cs := [pool2]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead2])

def pool42 : List FTab := [20543,270273,532610,6391320,16515072]

set_option maxHeartbeats 0 in
theorem dead42 : fits 4 pool42 = false :=
  replay_node (cs := [pool2]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead2])

def pool43 : List FTab := [21055,270273,532610,4260880,16515072]

set_option maxHeartbeats 0 in
theorem dead43 : fits 4 pool43 = false :=
  replay_node (cs := [pool3]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead3])

def pool44 : List FTab := [21567,270273,532610,2130440,16515072]

set_option maxHeartbeats 0 in
theorem dead44 : fits 4 pool44 = false :=
  replay_node (cs := [pool4]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead4])

def pool45 : List FTab := [258048,270273,532671,1065220,16614975]

set_option maxHeartbeats 0 in
theorem dead45 : fits 4 pool45 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool46 : List FTab := [258048,270273,532671,1065279,16614936]

set_option maxHeartbeats 0 in
theorem dead46 : fits 4 pool46 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool47 : List FTab := [258048,270335,532610,1065220,16614975]

set_option maxHeartbeats 0 in
theorem dead47 : fits 4 pool47 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool48 : List FTab := [258048,270335,532671,1065220,16614936]

set_option maxHeartbeats 0 in
theorem dead48 : fits 4 pool48 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool49 : List FTab := [258111,270273,532610,1065279,16614936]

set_option maxHeartbeats 0 in
theorem dead49 : fits 4 pool49 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool50 : List FTab := [258111,270335,532610,1065220,16614936]

set_option maxHeartbeats 0 in
theorem dead50 : fits 4 pool50 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool51 : List FTab := [266305,532610,1069055,6551103,16515072]

set_option maxHeartbeats 0 in
theorem dead51 : fits 4 pool51 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool52 : List FTab := [266305,532671,1068996,6551064,16515135]

set_option maxHeartbeats 0 in
theorem dead52 : fits 4 pool52 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool53 : List FTab := [266305,532671,1069055,6551064,16515072]

set_option maxHeartbeats 0 in
theorem dead53 : fits 4 pool53 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool54 : List FTab := [266305,782466,1069055,6391359,16515072]

set_option maxHeartbeats 0 in
theorem dead54 : fits 4 pool54 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool55 : List FTab := [266305,782527,1068996,6391320,16515135]

set_option maxHeartbeats 0 in
theorem dead55 : fits 4 pool55 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool56 : List FTab := [266305,782527,1069055,6391320,16515072]

set_option maxHeartbeats 0 in
theorem dead56 : fits 4 pool56 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool57 : List FTab := [266367,532610,1068996,6551064,16515135]

set_option maxHeartbeats 0 in
theorem dead57 : fits 4 pool57 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool58 : List FTab := [266367,532610,1068996,6551103,16515072]

set_option maxHeartbeats 0 in
theorem dead58 : fits 4 pool58 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool59 : List FTab := [266367,532671,1068996,6551064,16515072]

set_option maxHeartbeats 0 in
theorem dead59 : fits 4 pool59 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool60 : List FTab := [266367,782466,1068996,6391320,16515135]

set_option maxHeartbeats 0 in
theorem dead60 : fits 4 pool60 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool61 : List FTab := [266367,782466,1068996,6391359,16515072]

set_option maxHeartbeats 0 in
theorem dead61 : fits 4 pool61 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool62 : List FTab := [266367,782527,1068996,6391320,16515072]

set_option maxHeartbeats 0 in
theorem dead62 : fits 4 pool62 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool63 : List FTab := [270273,532610,1065279,2355775,16581648]

set_option maxHeartbeats 0 in
theorem dead63 : fits 4 pool63 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool64 : List FTab := [270273,532610,1065279,4453439,16548360]

set_option maxHeartbeats 0 in
theorem dead64 : fits 4 pool64 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool65 : List FTab := [270273,532610,1065279,6551103,16515072]

set_option maxHeartbeats 0 in
theorem dead65 : fits 4 pool65 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool66 : List FTab := [270273,532671,1065220,2355720,16581695]

set_option maxHeartbeats 0 in
theorem dead66 : fits 4 pool66 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool67 : List FTab := [270273,532671,1065220,4453392,16548415]

set_option maxHeartbeats 0 in
theorem dead67 : fits 4 pool67 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool68 : List FTab := [270273,532671,1065220,6551064,16515135]

set_option maxHeartbeats 0 in
theorem dead68 : fits 4 pool68 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool69 : List FTab := [270273,532671,1065279,2355720,16581648]

set_option maxHeartbeats 0 in
theorem dead69 : fits 4 pool69 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool70 : List FTab := [270273,532671,1065279,4453392,16548360]

set_option maxHeartbeats 0 in
theorem dead70 : fits 4 pool70 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool71 : List FTab := [270273,532671,1065279,6551064,16515072]

set_option maxHeartbeats 0 in
theorem dead71 : fits 4 pool71 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool72 : List FTab := [270273,782466,1065279,6391359,16515072]

set_option maxHeartbeats 0 in
theorem dead72 : fits 4 pool72 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool73 : List FTab := [270273,782527,1065220,6391320,16515135]

set_option maxHeartbeats 0 in
theorem dead73 : fits 4 pool73 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool74 : List FTab := [270273,782527,1065279,6391320,16515072]

set_option maxHeartbeats 0 in
theorem dead74 : fits 4 pool74 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool75 : List FTab := [270335,532610,1065220,2355720,16581695]

set_option maxHeartbeats 0 in
theorem dead75 : fits 4 pool75 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool76 : List FTab := [270335,532610,1065220,2355775,16581648]

set_option maxHeartbeats 0 in
theorem dead76 : fits 4 pool76 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool77 : List FTab := [270335,532610,1065220,4453392,16548415]

set_option maxHeartbeats 0 in
theorem dead77 : fits 4 pool77 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool78 : List FTab := [270335,532610,1065220,4453439,16548360]

set_option maxHeartbeats 0 in
theorem dead78 : fits 4 pool78 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool79 : List FTab := [270335,532610,1065220,6551064,16515135]

set_option maxHeartbeats 0 in
theorem dead79 : fits 4 pool79 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool80 : List FTab := [270335,532610,1065220,6551103,16515072]

set_option maxHeartbeats 0 in
theorem dead80 : fits 4 pool80 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool81 : List FTab := [270335,532671,1065220,2355720,16581648]

set_option maxHeartbeats 0 in
theorem dead81 : fits 4 pool81 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool82 : List FTab := [270335,532671,1065220,4453392,16548360]

set_option maxHeartbeats 0 in
theorem dead82 : fits 4 pool82 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool83 : List FTab := [270335,532671,1065220,6551064,16515072]

set_option maxHeartbeats 0 in
theorem dead83 : fits 4 pool83 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool84 : List FTab := [270335,782466,1065220,6391320,16515135]

set_option maxHeartbeats 0 in
theorem dead84 : fits 4 pool84 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool85 : List FTab := [270335,782466,1065220,6391359,16515072]

set_option maxHeartbeats 0 in
theorem dead85 : fits 4 pool85 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool86 : List FTab := [270335,782527,1065220,6391320,16515072]

set_option maxHeartbeats 0 in
theorem dead86 : fits 4 pool86 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool87 : List FTab := [63,1536,4032,266305,782466,16531716]

set_option maxHeartbeats 0 in
theorem dead87 : fits 5 pool87 = false :=
  replay_node (cs := [pool7,pool23]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead7, dead23])

def pool88 : List FTab := [63,1536,266305,782466,1068996,16515072]

set_option maxHeartbeats 0 in
theorem dead88 : fits 5 pool88 = false :=
  replay_node (cs := [pool14,pool24]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead14, dead24])

def pool89 : List FTab := [63,1536,270273,782466,1065220,16515072]

set_option maxHeartbeats 0 in
theorem dead89 : fits 5 pool89 = false :=
  replay_node (cs := [pool15,pool18,pool25]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead15, dead18, dead25])

def pool90 : List FTab := [63,1664,258048,266305,532610,16531716]

set_option maxHeartbeats 0 in
theorem dead90 : fits 5 pool90 = false :=
  replay_node (cs := [pool6,pool26]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead6, dead26])

def pool91 : List FTab := [63,1664,266305,782466,1065220,16515072]

set_option maxHeartbeats 0 in
theorem dead91 : fits 5 pool91 = false :=
  replay_node (cs := [pool6,pool27]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead6, dead27])

def pool92 : List FTab := [63,4032,20480,266305,532610,16614936]

set_option maxHeartbeats 0 in
theorem dead92 : fits 5 pool92 = false :=
  replay_node (cs := [pool9,pool28]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead9, dead28])

def pool93 : List FTab := [63,4032,258048,266305,534146,16531716]

set_option maxHeartbeats 0 in
theorem dead93 : fits 5 pool93 = false :=
  replay_node (cs := [pool7]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead7])

def pool94 : List FTab := [63,4032,258048,282689,532610,16614936]

set_option maxHeartbeats 0 in
theorem dead94 : fits 5 pool94 = false :=
  replay_node (cs := [pool13]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead13])

def pool95 : List FTab := [63,4032,259584,266305,532610,16531716]

set_option maxHeartbeats 0 in
theorem dead95 : fits 5 pool95 = false :=
  replay_node (cs := [pool7]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead7])

def pool96 : List FTab := [63,4032,266305,782466,1065220,16516608]

set_option maxHeartbeats 0 in
theorem dead96 : fits 5 pool96 = false :=
  replay_node (cs := [pool15]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead15])

def pool97 : List FTab := [63,4032,266305,782466,2131464,16531716]

set_option maxHeartbeats 0 in
theorem dead97 : fits 5 pool97 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool98 : List FTab := [63,4032,266305,782466,4261392,16531716]

set_option maxHeartbeats 0 in
theorem dead98 : fits 5 pool98 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool99 : List FTab := [63,4032,266305,782466,6391320,16531456]

set_option maxHeartbeats 0 in
theorem dead99 : fits 5 pool99 = false :=
  replay_node (cs := [pool16]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead16])

def pool100 : List FTab := [63,4032,266305,782466,6391320,16531775]

set_option maxHeartbeats 0 in
theorem dead100 : fits 5 pool100 = false :=
  replay_node (cs := [pool29,pool30]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead29, dead30])

def pool101 : List FTab := [63,4032,266305,782466,6391359,16531716]

set_option maxHeartbeats 0 in
theorem dead101 : fits 5 pool101 = false :=
  replay_node (cs := [pool31,pool33]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead31, dead33])

def pool102 : List FTab := [63,4032,266305,782466,6551064,16531716]

set_option maxHeartbeats 0 in
theorem dead102 : fits 5 pool102 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool103 : List FTab := [63,4032,266305,782466,6923930,16531716]

set_option maxHeartbeats 0 in
theorem dead103 : fits 5 pool103 = false :=
  replay_node (cs := [pool6]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead6])

def pool104 : List FTab := [63,4032,266305,782466,7075482,16531716]

set_option maxHeartbeats 0 in
theorem dead104 : fits 5 pool104 = false :=
  replay_node (cs := [pool6]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead6])

def pool105 : List FTab := [63,4032,266305,782466,16531716,16614936]

set_option maxHeartbeats 0 in
theorem dead105 : fits 5 pool105 = false :=
  replay_node (cs := [pool17]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead17])

def pool106 : List FTab := [63,4032,266305,782527,6391320,16531716]

set_option maxHeartbeats 0 in
theorem dead106 : fits 5 pool106 = false :=
  replay_node (cs := [pool29,pool32,pool34]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead29, dead32, dead34])

def pool107 : List FTab := [63,4032,266305,782978,4260880,16531716]

set_option maxHeartbeats 0 in
theorem dead107 : fits 5 pool107 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool108 : List FTab := [63,4032,266305,783490,2130440,16531716]

set_option maxHeartbeats 0 in
theorem dead108 : fits 5 pool108 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool109 : List FTab := [63,4032,266305,784002,1065220,16515072]

set_option maxHeartbeats 0 in
theorem dead109 : fits 5 pool109 = false :=
  replay_node (cs := [pool7,pool14,pool18]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead7, dead14, dead18])

def pool110 : List FTab := [63,4032,266305,2880138,4977810,16531716]

set_option maxHeartbeats 0 in
theorem dead110 : fits 5 pool110 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool111 : List FTab := [63,4032,266367,782466,6391320,16531716]

set_option maxHeartbeats 0 in
theorem dead111 : fits 5 pool111 = false :=
  replay_node (cs := [pool30,pool31,pool32]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead30, dead31, dead32])

def pool112 : List FTab := [63,4032,282689,532610,2355720,16581648]

set_option maxHeartbeats 0 in
theorem dead112 : fits 5 pool112 = false :=
  replay_node (cs := [pool19]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead19])

def pool113 : List FTab := [63,4032,282689,532610,4453392,16548360]

set_option maxHeartbeats 0 in
theorem dead113 : fits 5 pool113 = false :=
  replay_node (cs := [pool20]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead20])

def pool114 : List FTab := [63,4032,282689,532610,6551064,16515072]

set_option maxHeartbeats 0 in
theorem dead114 : fits 5 pool114 = false :=
  replay_node (cs := [pool21]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead21])

def pool115 : List FTab := [63,4032,282689,782466,6391320,16515072]

set_option maxHeartbeats 0 in
theorem dead115 : fits 5 pool115 = false :=
  replay_node (cs := [pool22]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead22])

def pool116 : List FTab := [63,4095,266305,782466,6391320,16531716]

set_option maxHeartbeats 0 in
theorem dead116 : fits 5 pool116 = false :=
  replay_node (cs := [pool33,pool34]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead33, dead34])

def pool117 : List FTab := [63,16384,258048,270273,532610,16614936]

set_option maxHeartbeats 0 in
theorem dead117 : fits 5 pool117 = false :=
  replay_node (cs := [pool13,pool35]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead13, dead35])

def pool118 : List FTab := [63,16384,270273,532610,2355720,16581648]

set_option maxHeartbeats 0 in
theorem dead118 : fits 5 pool118 = false :=
  replay_node (cs := [pool19,pool36]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead19, dead36])

def pool119 : List FTab := [63,16384,270273,532610,4453392,16548360]

set_option maxHeartbeats 0 in
theorem dead119 : fits 5 pool119 = false :=
  replay_node (cs := [pool20,pool37]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead20, dead37])

def pool120 : List FTab := [63,16384,270273,532610,6551064,16515072]

set_option maxHeartbeats 0 in
theorem dead120 : fits 5 pool120 = false :=
  replay_node (cs := [pool21,pool38]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead21, dead38])

def pool121 : List FTab := [63,16384,270273,782466,6391320,16515072]

set_option maxHeartbeats 0 in
theorem dead121 : fits 5 pool121 = false :=
  replay_node (cs := [pool16,pool22,pool39]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead16, dead22, dead39])

def pool122 : List FTab := [63,20416,258048,266305,532610,16614936]

set_option maxHeartbeats 0 in
theorem dead122 : fits 5 pool122 = false :=
  replay_node (cs := [pool13]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead13])

def pool123 : List FTab := [63,20416,266305,532610,2355720,16581648]

set_option maxHeartbeats 0 in
theorem dead123 : fits 5 pool123 = false :=
  replay_node (cs := [pool19]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead19])

def pool124 : List FTab := [63,20416,266305,532610,4453392,16548360]

set_option maxHeartbeats 0 in
theorem dead124 : fits 5 pool124 = false :=
  replay_node (cs := [pool20]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead20])

def pool125 : List FTab := [63,20416,266305,532610,6551064,16515072]

set_option maxHeartbeats 0 in
theorem dead125 : fits 5 pool125 = false :=
  replay_node (cs := [pool21]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead21])

def pool126 : List FTab := [63,20416,266305,782466,6391320,16515072]

set_option maxHeartbeats 0 in
theorem dead126 : fits 5 pool126 = false :=
  replay_node (cs := [pool22]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead22])

def pool127 : List FTab := [63,20480,270273,532610,2130440,16581648]

set_option maxHeartbeats 0 in
theorem dead127 : fits 5 pool127 = false :=
  replay_node (cs := [pool9,pool40]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead9, dead40])

def pool128 : List FTab := [63,20480,270273,532610,4260880,16548360]

set_option maxHeartbeats 0 in
theorem dead128 : fits 5 pool128 = false :=
  replay_node (cs := [pool9,pool41]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead9, dead41])

def pool129 : List FTab := [63,20480,270273,532610,6391320,16515072]

set_option maxHeartbeats 0 in
theorem dead129 : fits 5 pool129 = false :=
  replay_node (cs := [pool9,pool42]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead9, dead42])

def pool130 : List FTab := [63,20992,270273,532610,4260880,16515072]

set_option maxHeartbeats 0 in
theorem dead130 : fits 5 pool130 = false :=
  replay_node (cs := [pool10,pool43]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead10, dead43])

def pool131 : List FTab := [63,21504,270273,532610,2130440,16515072]

set_option maxHeartbeats 0 in
theorem dead131 : fits 5 pool131 = false :=
  replay_node (cs := [pool11,pool44]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead11, dead44])

def pool132 : List FTab := [63,258048,266305,534146,1068996,16515072]

set_option maxHeartbeats 0 in
theorem dead132 : fits 5 pool132 = false :=
  replay_node (cs := [pool14]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead14])

def pool133 : List FTab := [63,258048,270273,532610,1065220,16516608]

set_option maxHeartbeats 0 in
theorem dead133 : fits 5 pool133 = false :=
  replay_node (cs := [pool15]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead15])

def pool134 : List FTab := [63,258048,270273,532610,1065220,16549384]

set_option maxHeartbeats 0 in
theorem dead134 : fits 5 pool134 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool135 : List FTab := [63,258048,270273,532610,1065220,16582160]

set_option maxHeartbeats 0 in
theorem dead135 : fits 5 pool135 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool136 : List FTab := [63,258048,270273,532610,1065220,16614936]

set_option maxHeartbeats 0 in
theorem dead136 : fits 5 pool136 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool137 : List FTab := [63,258048,270273,532610,1065220,16614975]

set_option maxHeartbeats 0 in
theorem dead137 : fits 5 pool137 = false :=
  replay_node (cs := [pool45,pool47]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead45, dead47])

def pool138 : List FTab := [63,258048,270273,532610,1065279,16614936]

set_option maxHeartbeats 0 in
theorem dead138 : fits 5 pool138 = false :=
  replay_node (cs := [pool46,pool49]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead46, dead49])

def pool139 : List FTab := [63,258048,270273,532610,1068996,16614936]

set_option maxHeartbeats 0 in
theorem dead139 : fits 5 pool139 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool140 : List FTab := [63,258048,270273,532610,1331525,16614936]

set_option maxHeartbeats 0 in
theorem dead140 : fits 5 pool140 = false :=
  replay_node (cs := [pool9]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead9])

def pool141 : List FTab := [63,258048,270273,532610,1335237,16614936]

set_option maxHeartbeats 0 in
theorem dead141 : fits 5 pool141 = false :=
  replay_node (cs := [pool9]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead9])

def pool142 : List FTab := [63,258048,270273,532610,6391320,16531456]

set_option maxHeartbeats 0 in
theorem dead142 : fits 5 pool142 = false :=
  replay_node (cs := [pool16]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead16])

def pool143 : List FTab := [63,258048,270273,532610,16531716,16614936]

set_option maxHeartbeats 0 in
theorem dead143 : fits 5 pool143 = false :=
  replay_node (cs := [pool17]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead17])

def pool144 : List FTab := [63,258048,270273,532671,1065220,16614936]

set_option maxHeartbeats 0 in
theorem dead144 : fits 5 pool144 = false :=
  replay_node (cs := [pool45,pool46,pool48]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead45, dead46, dead48])

def pool145 : List FTab := [63,258048,270273,533122,1065220,16581648]

set_option maxHeartbeats 0 in
theorem dead145 : fits 5 pool145 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool146 : List FTab := [63,258048,270273,533634,1065220,16548360]

set_option maxHeartbeats 0 in
theorem dead146 : fits 5 pool146 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool147 : List FTab := [63,258048,270273,534146,1065220,16515072]

set_option maxHeartbeats 0 in
theorem dead147 : fits 5 pool147 = false :=
  replay_node (cs := [pool18]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead18])

def pool148 : List FTab := [63,258048,270335,532610,1065220,16614936]

set_option maxHeartbeats 0 in
theorem dead148 : fits 5 pool148 = false :=
  replay_node (cs := [pool47,pool48,pool50]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead47, dead48, dead50])

def pool149 : List FTab := [63,258048,286657,532610,2130440,16581648]

set_option maxHeartbeats 0 in
theorem dead149 : fits 5 pool149 = false :=
  replay_node (cs := [pool13,pool19]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead13, dead19])

def pool150 : List FTab := [63,258048,286657,532610,4260880,16548360]

set_option maxHeartbeats 0 in
theorem dead150 : fits 5 pool150 = false :=
  replay_node (cs := [pool13,pool20]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead13, dead20])

def pool151 : List FTab := [63,258048,286657,532610,6391320,16515072]

set_option maxHeartbeats 0 in
theorem dead151 : fits 5 pool151 = false :=
  replay_node (cs := [pool13,pool21,pool22]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead13, dead21, dead22])

def pool152 : List FTab := [63,258111,270273,532610,1065220,16614936]

set_option maxHeartbeats 0 in
theorem dead152 : fits 5 pool152 = false :=
  replay_node (cs := [pool49,pool50]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead49, dead50])

def pool153 : List FTab := [63,258560,270273,532610,1065220,16581648]

set_option maxHeartbeats 0 in
theorem dead153 : fits 5 pool153 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool154 : List FTab := [63,259072,270273,532610,1065220,16548360]

set_option maxHeartbeats 0 in
theorem dead154 : fits 5 pool154 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool155 : List FTab := [63,259584,266305,532610,1068996,16515072]

set_option maxHeartbeats 0 in
theorem dead155 : fits 5 pool155 = false :=
  replay_node (cs := [pool14]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead14])

def pool156 : List FTab := [63,259584,270273,532610,1065220,16515072]

set_option maxHeartbeats 0 in
theorem dead156 : fits 5 pool156 = false :=
  replay_node (cs := [pool18]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead18])

def pool157 : List FTab := [63,266305,270273,782466,6391320,16531716]

set_option maxHeartbeats 0 in
theorem dead157 : fits 5 pool157 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool158 : List FTab := [63,266305,532610,1068996,2356744,16515072]

set_option maxHeartbeats 0 in
theorem dead158 : fits 5 pool158 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool159 : List FTab := [63,266305,532610,1068996,4453904,16515072]

set_option maxHeartbeats 0 in
theorem dead159 : fits 5 pool159 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool160 : List FTab := [63,266305,532610,1068996,6551064,16515072]

set_option maxHeartbeats 0 in
theorem dead160 : fits 5 pool160 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool161 : List FTab := [63,266305,532610,1068996,6551064,16515135]

set_option maxHeartbeats 0 in
theorem dead161 : fits 5 pool161 = false :=
  replay_node (cs := [pool52,pool57]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead52, dead57])

def pool162 : List FTab := [63,266305,532610,1068996,6551064,16531716]

set_option maxHeartbeats 0 in
theorem dead162 : fits 5 pool162 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool163 : List FTab := [63,266305,532610,1068996,6551064,16548360]

set_option maxHeartbeats 0 in
theorem dead163 : fits 5 pool163 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool164 : List FTab := [63,266305,532610,1068996,6551064,16581648]

set_option maxHeartbeats 0 in
theorem dead164 : fits 5 pool164 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool165 : List FTab := [63,266305,532610,1068996,6551064,16614936]

set_option maxHeartbeats 0 in
theorem dead165 : fits 5 pool165 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool166 : List FTab := [63,266305,532610,1068996,6551064,16648224]

set_option maxHeartbeats 0 in
theorem dead166 : fits 5 pool166 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool167 : List FTab := [63,266305,532610,1068996,6551103,16515072]

set_option maxHeartbeats 0 in
theorem dead167 : fits 5 pool167 = false :=
  replay_node (cs := [pool51,pool58]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead51, dead58])

def pool168 : List FTab := [63,266305,532610,1068996,7075482,16515072]

set_option maxHeartbeats 0 in
theorem dead168 : fits 5 pool168 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool169 : List FTab := [63,266305,532610,1069055,6551064,16515072]

set_option maxHeartbeats 0 in
theorem dead169 : fits 5 pool169 = false :=
  replay_node (cs := [pool51,pool53]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead51, dead53])

def pool170 : List FTab := [63,266305,532610,1335237,6551064,16515072]

set_option maxHeartbeats 0 in
theorem dead170 : fits 5 pool170 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool171 : List FTab := [63,266305,532671,1068996,6551064,16515072]

set_option maxHeartbeats 0 in
theorem dead171 : fits 5 pool171 = false :=
  replay_node (cs := [pool52,pool53,pool59]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead52, dead53, dead59])

def pool172 : List FTab := [63,266305,533122,1068996,4453392,16515072]

set_option maxHeartbeats 0 in
theorem dead172 : fits 5 pool172 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool173 : List FTab := [63,266305,533634,1068996,2355720,16515072]

set_option maxHeartbeats 0 in
theorem dead173 : fits 5 pool173 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool174 : List FTab := [63,266305,782466,1068996,2131464,16515072]

set_option maxHeartbeats 0 in
theorem dead174 : fits 5 pool174 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool175 : List FTab := [63,266305,782466,1068996,4261392,16515072]

set_option maxHeartbeats 0 in
theorem dead175 : fits 5 pool175 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool176 : List FTab := [63,266305,782466,1068996,6391320,16515135]

set_option maxHeartbeats 0 in
theorem dead176 : fits 5 pool176 = false :=
  replay_node (cs := [pool55,pool60]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead55, dead60])

def pool177 : List FTab := [63,266305,782466,1068996,6391320,16531716]

set_option maxHeartbeats 0 in
theorem dead177 : fits 5 pool177 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool178 : List FTab := [63,266305,782466,1068996,6391359,16515072]

set_option maxHeartbeats 0 in
theorem dead178 : fits 5 pool178 = false :=
  replay_node (cs := [pool54,pool61]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead54, dead61])

def pool179 : List FTab := [63,266305,782466,1068996,6551064,16515072]

set_option maxHeartbeats 0 in
theorem dead179 : fits 5 pool179 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool180 : List FTab := [63,266305,782466,1068996,6923930,16515072]

set_option maxHeartbeats 0 in
theorem dead180 : fits 5 pool180 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool181 : List FTab := [63,266305,782466,1068996,7075482,16515072]

set_option maxHeartbeats 0 in
theorem dead181 : fits 5 pool181 = false :=
  replay_node (cs := [pool8]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead8])

def pool182 : List FTab := [63,266305,782466,1069055,6391320,16515072]

set_option maxHeartbeats 0 in
theorem dead182 : fits 5 pool182 = false :=
  replay_node (cs := [pool54,pool56]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead54, dead56])

def pool183 : List FTab := [63,266305,782466,1335237,6391320,16515072]

set_option maxHeartbeats 0 in
theorem dead183 : fits 5 pool183 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool184 : List FTab := [63,266305,782527,1068996,6391320,16515072]

set_option maxHeartbeats 0 in
theorem dead184 : fits 5 pool184 = false :=
  replay_node (cs := [pool55,pool56,pool62]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead55, dead56, dead62])

def pool185 : List FTab := [63,266305,782978,1068996,4260880,16515072]

set_option maxHeartbeats 0 in
theorem dead185 : fits 5 pool185 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool186 : List FTab := [63,266305,783490,1068996,2130440,16515072]

set_option maxHeartbeats 0 in
theorem dead186 : fits 5 pool186 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool187 : List FTab := [63,266305,1068996,2663050,4977810,16515072]

set_option maxHeartbeats 0 in
theorem dead187 : fits 5 pool187 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool188 : List FTab := [63,266305,1068996,2880138,4793490,16515072]

set_option maxHeartbeats 0 in
theorem dead188 : fits 5 pool188 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool189 : List FTab := [63,266305,1068996,2880138,4977810,16515072]

set_option maxHeartbeats 0 in
theorem dead189 : fits 5 pool189 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool190 : List FTab := [63,266367,532610,1068996,6551064,16515072]

set_option maxHeartbeats 0 in
theorem dead190 : fits 5 pool190 = false :=
  replay_node (cs := [pool57,pool58,pool59]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead57, dead58, dead59])

def pool191 : List FTab := [63,266367,782466,1068996,6391320,16515072]

set_option maxHeartbeats 0 in
theorem dead191 : fits 5 pool191 = false :=
  replay_node (cs := [pool60,pool61,pool62]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead60, dead61, dead62])

def pool192 : List FTab := [63,270273,532610,782466,1065220,16614936]

set_option maxHeartbeats 0 in
theorem dead192 : fits 5 pool192 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool193 : List FTab := [63,270273,532610,1065220,2355720,16516096]

set_option maxHeartbeats 0 in
theorem dead193 : fits 5 pool193 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool194 : List FTab := [63,270273,532610,1065220,2355720,16581695]

set_option maxHeartbeats 0 in
theorem dead194 : fits 5 pool194 = false :=
  replay_node (cs := [pool66,pool75]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead66, dead75])

def pool195 : List FTab := [63,270273,532610,1065220,2355720,16614936]

set_option maxHeartbeats 0 in
theorem dead195 : fits 5 pool195 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool196 : List FTab := [63,270273,532610,1065220,2355775,16581648]

set_option maxHeartbeats 0 in
theorem dead196 : fits 5 pool196 = false :=
  replay_node (cs := [pool63,pool76]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead63, dead76])

def pool197 : List FTab := [63,270273,532610,1065220,2356744,16515072]

set_option maxHeartbeats 0 in
theorem dead197 : fits 5 pool197 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool198 : List FTab := [63,270273,532610,1065220,2880138,16581648]

set_option maxHeartbeats 0 in
theorem dead198 : fits 5 pool198 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool199 : List FTab := [63,270273,532610,1065220,4453392,16515584]

set_option maxHeartbeats 0 in
theorem dead199 : fits 5 pool199 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool200 : List FTab := [63,270273,532610,1065220,4453392,16548415]

set_option maxHeartbeats 0 in
theorem dead200 : fits 5 pool200 = false :=
  replay_node (cs := [pool67,pool77]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead67, dead77])

def pool201 : List FTab := [63,270273,532610,1065220,4453392,16614936]

set_option maxHeartbeats 0 in
theorem dead201 : fits 5 pool201 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool202 : List FTab := [63,270273,532610,1065220,4453439,16548360]

set_option maxHeartbeats 0 in
theorem dead202 : fits 5 pool202 = false :=
  replay_node (cs := [pool64,pool78]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead64, dead78])

def pool203 : List FTab := [63,270273,532610,1065220,4453904,16515072]

set_option maxHeartbeats 0 in
theorem dead203 : fits 5 pool203 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool204 : List FTab := [63,270273,532610,1065220,4977810,16548360]

set_option maxHeartbeats 0 in
theorem dead204 : fits 5 pool204 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool205 : List FTab := [63,270273,532610,1065220,6551064,16515072]

set_option maxHeartbeats 0 in
theorem dead205 : fits 5 pool205 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool206 : List FTab := [63,270273,532610,1065220,6551064,16515135]

set_option maxHeartbeats 0 in
theorem dead206 : fits 5 pool206 = false :=
  replay_node (cs := [pool68,pool79]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead68, dead79])

def pool207 : List FTab := [63,270273,532610,1065220,6551064,16548360]

set_option maxHeartbeats 0 in
theorem dead207 : fits 5 pool207 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool208 : List FTab := [63,270273,532610,1065220,6551064,16581648]

set_option maxHeartbeats 0 in
theorem dead208 : fits 5 pool208 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool209 : List FTab := [63,270273,532610,1065220,6551064,16614936]

set_option maxHeartbeats 0 in
theorem dead209 : fits 5 pool209 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool210 : List FTab := [63,270273,532610,1065220,6551103,16515072]

set_option maxHeartbeats 0 in
theorem dead210 : fits 5 pool210 = false :=
  replay_node (cs := [pool65,pool80]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead65, dead80])

def pool211 : List FTab := [63,270273,532610,1065220,7075482,16515072]

set_option maxHeartbeats 0 in
theorem dead211 : fits 5 pool211 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool212 : List FTab := [63,270273,532610,1065279,2355720,16581648]

set_option maxHeartbeats 0 in
theorem dead212 : fits 5 pool212 = false :=
  replay_node (cs := [pool63,pool69]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead63, dead69])

def pool213 : List FTab := [63,270273,532610,1065279,4453392,16548360]

set_option maxHeartbeats 0 in
theorem dead213 : fits 5 pool213 = false :=
  replay_node (cs := [pool64,pool70]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead64, dead70])

def pool214 : List FTab := [63,270273,532610,1065279,6551064,16515072]

set_option maxHeartbeats 0 in
theorem dead214 : fits 5 pool214 = false :=
  replay_node (cs := [pool65,pool71]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead65, dead71])

def pool215 : List FTab := [63,270273,532610,1068996,2355720,16581648]

set_option maxHeartbeats 0 in
theorem dead215 : fits 5 pool215 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool216 : List FTab := [63,270273,532610,1068996,4453392,16548360]

set_option maxHeartbeats 0 in
theorem dead216 : fits 5 pool216 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool217 : List FTab := [63,270273,532610,1068996,6551064,16515072]

set_option maxHeartbeats 0 in
theorem dead217 : fits 5 pool217 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool218 : List FTab := [63,270273,532610,1331525,2355720,16581648]

set_option maxHeartbeats 0 in
theorem dead218 : fits 5 pool218 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool219 : List FTab := [63,270273,532610,1331525,4453392,16548360]

set_option maxHeartbeats 0 in
theorem dead219 : fits 5 pool219 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool220 : List FTab := [63,270273,532610,1331525,6551064,16515072]

set_option maxHeartbeats 0 in
theorem dead220 : fits 5 pool220 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool221 : List FTab := [63,270273,532610,1335237,2355720,16581648]

set_option maxHeartbeats 0 in
theorem dead221 : fits 5 pool221 = false :=
  replay_node (cs := [pool10]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead10])

def pool222 : List FTab := [63,270273,532610,1335237,4453392,16548360]

set_option maxHeartbeats 0 in
theorem dead222 : fits 5 pool222 = false :=
  replay_node (cs := [pool11]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead11])

def pool223 : List FTab := [63,270273,532610,1335237,6551064,16515072]

set_option maxHeartbeats 0 in
theorem dead223 : fits 5 pool223 = false :=
  replay_node (cs := [pool12]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead12])

def pool224 : List FTab := [63,270273,532671,1065220,2355720,16581648]

set_option maxHeartbeats 0 in
theorem dead224 : fits 5 pool224 = false :=
  replay_node (cs := [pool66,pool69,pool81]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead66, dead69, dead81])

def pool225 : List FTab := [63,270273,532671,1065220,4453392,16548360]

set_option maxHeartbeats 0 in
theorem dead225 : fits 5 pool225 = false :=
  replay_node (cs := [pool67,pool70,pool82]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead67, dead70, dead82])

def pool226 : List FTab := [63,270273,532671,1065220,6551064,16515072]

set_option maxHeartbeats 0 in
theorem dead226 : fits 5 pool226 = false :=
  replay_node (cs := [pool68,pool71,pool83]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead68, dead71, dead83])

def pool227 : List FTab := [63,270273,533122,1065220,4453392,16515072]

set_option maxHeartbeats 0 in
theorem dead227 : fits 5 pool227 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool228 : List FTab := [63,270273,533634,1065220,2355720,16515072]

set_option maxHeartbeats 0 in
theorem dead228 : fits 5 pool228 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool229 : List FTab := [63,270273,782466,1065220,2130440,16516096]

set_option maxHeartbeats 0 in
theorem dead229 : fits 5 pool229 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool230 : List FTab := [63,270273,782466,1065220,2131464,16515072]

set_option maxHeartbeats 0 in
theorem dead230 : fits 5 pool230 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool231 : List FTab := [63,270273,782466,1065220,2663050,16581648]

set_option maxHeartbeats 0 in
theorem dead231 : fits 5 pool231 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool232 : List FTab := [63,270273,782466,1065220,4260880,16515584]

set_option maxHeartbeats 0 in
theorem dead232 : fits 5 pool232 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool233 : List FTab := [63,270273,782466,1065220,4261392,16515072]

set_option maxHeartbeats 0 in
theorem dead233 : fits 5 pool233 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool234 : List FTab := [63,270273,782466,1065220,4793490,16548360]

set_option maxHeartbeats 0 in
theorem dead234 : fits 5 pool234 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool235 : List FTab := [63,270273,782466,1065220,6391320,16515135]

set_option maxHeartbeats 0 in
theorem dead235 : fits 5 pool235 = false :=
  replay_node (cs := [pool73,pool84]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead73, dead84])

def pool236 : List FTab := [63,270273,782466,1065220,6391359,16515072]

set_option maxHeartbeats 0 in
theorem dead236 : fits 5 pool236 = false :=
  replay_node (cs := [pool72,pool85]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead72, dead85])

def pool237 : List FTab := [63,270273,782466,1065220,6551064,16515072]

set_option maxHeartbeats 0 in
theorem dead237 : fits 5 pool237 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool238 : List FTab := [63,270273,782466,1065220,6923930,16515072]

set_option maxHeartbeats 0 in
theorem dead238 : fits 5 pool238 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool239 : List FTab := [63,270273,782466,1065220,7075482,16515072]

set_option maxHeartbeats 0 in
theorem dead239 : fits 5 pool239 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool240 : List FTab := [63,270273,782466,1065220,16515072,16614936]

set_option maxHeartbeats 0 in
theorem dead240 : fits 5 pool240 = false :=
  replay_node (cs := [pool17]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead17])

def pool241 : List FTab := [63,270273,782466,1065220,16548360,16581648]

set_option maxHeartbeats 0 in
theorem dead241 : fits 5 pool241 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool242 : List FTab := [63,270273,782466,1065279,6391320,16515072]

set_option maxHeartbeats 0 in
theorem dead242 : fits 5 pool242 = false :=
  replay_node (cs := [pool72,pool74]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead72, dead74])

def pool243 : List FTab := [63,270273,782466,1068996,6391320,16515072]

set_option maxHeartbeats 0 in
theorem dead243 : fits 5 pool243 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool244 : List FTab := [63,270273,782466,1331525,6391320,16515072]

set_option maxHeartbeats 0 in
theorem dead244 : fits 5 pool244 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool245 : List FTab := [63,270273,782466,1335237,6391320,16515072]

set_option maxHeartbeats 0 in
theorem dead245 : fits 5 pool245 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool246 : List FTab := [63,270273,782466,2130440,4260880,16531456]

set_option maxHeartbeats 0 in
theorem dead246 : fits 5 pool246 = false :=
  replay_node (cs := [pool16]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead16])

def pool247 : List FTab := [63,270273,782466,2130440,16531716,16581648]

set_option maxHeartbeats 0 in
theorem dead247 : fits 5 pool247 = false :=
  replay_node (cs := [pool17]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead17])

def pool248 : List FTab := [63,270273,782466,4260880,16531716,16548360]

set_option maxHeartbeats 0 in
theorem dead248 : fits 5 pool248 = false :=
  replay_node (cs := [pool17]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead17])

def pool249 : List FTab := [63,270273,782466,6391320,16515072,16531716]

set_option maxHeartbeats 0 in
theorem dead249 : fits 5 pool249 = false :=
  replay_node (cs := [pool17]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead17])

def pool250 : List FTab := [63,270273,782527,1065220,6391320,16515072]

set_option maxHeartbeats 0 in
theorem dead250 : fits 5 pool250 = false :=
  replay_node (cs := [pool73,pool74,pool86]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead73, dead74, dead86])

def pool251 : List FTab := [63,270273,782978,1065220,4260880,16515072]

set_option maxHeartbeats 0 in
theorem dead251 : fits 5 pool251 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool252 : List FTab := [63,270273,783490,1065220,2130440,16515072]

set_option maxHeartbeats 0 in
theorem dead252 : fits 5 pool252 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool253 : List FTab := [63,270273,1065220,2663050,4977810,16515072]

set_option maxHeartbeats 0 in
theorem dead253 : fits 5 pool253 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool254 : List FTab := [63,270273,1065220,2880138,4793490,16515072]

set_option maxHeartbeats 0 in
theorem dead254 : fits 5 pool254 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool255 : List FTab := [63,270273,1065220,2880138,4977810,16515072]

set_option maxHeartbeats 0 in
theorem dead255 : fits 5 pool255 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool256 : List FTab := [63,270335,532610,1065220,2355720,16581648]

set_option maxHeartbeats 0 in
theorem dead256 : fits 5 pool256 = false :=
  replay_node (cs := [pool75,pool76,pool81]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead75, dead76, dead81])

def pool257 : List FTab := [63,270335,532610,1065220,4453392,16548360]

set_option maxHeartbeats 0 in
theorem dead257 : fits 5 pool257 = false :=
  replay_node (cs := [pool77,pool78,pool82]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead77, dead78, dead82])

def pool258 : List FTab := [63,270335,532610,1065220,6551064,16515072]

set_option maxHeartbeats 0 in
theorem dead258 : fits 5 pool258 = false :=
  replay_node (cs := [pool79,pool80,pool83]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead79, dead80, dead83])

def pool259 : List FTab := [63,270335,782466,1065220,6391320,16515072]

set_option maxHeartbeats 0 in
theorem dead259 : fits 5 pool259 = false :=
  replay_node (cs := [pool84,pool85,pool86]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead84, dead85, dead86])

def pool260 : List FTab := [63,286657,532610,2130440,4453392,16515072]

set_option maxHeartbeats 0 in
theorem dead260 : fits 5 pool260 = false :=
  replay_node (cs := [pool20,pool21]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead20, dead21])

def pool261 : List FTab := [63,286657,532610,2355720,4260880,16515072]

set_option maxHeartbeats 0 in
theorem dead261 : fits 5 pool261 = false :=
  replay_node (cs := [pool19,pool21]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead19, dead21])

def pool262 : List FTab := [63,286657,782466,2130440,4260880,16515072]

set_option maxHeartbeats 0 in
theorem dead262 : fits 5 pool262 = false :=
  replay_node (cs := [pool22]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead22])

def pool263 : List FTab := [575,4032,266305,782466,4260880,16531716]

set_option maxHeartbeats 0 in
theorem dead263 : fits 5 pool263 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool264 : List FTab := [575,258048,270273,532610,1065220,16581648]

set_option maxHeartbeats 0 in
theorem dead264 : fits 5 pool264 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool265 : List FTab := [575,266305,532610,1068996,4453392,16515072]

set_option maxHeartbeats 0 in
theorem dead265 : fits 5 pool265 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool266 : List FTab := [575,266305,782466,1068996,4260880,16515072]

set_option maxHeartbeats 0 in
theorem dead266 : fits 5 pool266 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool267 : List FTab := [575,270273,532610,1065220,4453392,16515072]

set_option maxHeartbeats 0 in
theorem dead267 : fits 5 pool267 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool268 : List FTab := [575,270273,782466,1065220,4260880,16515072]

set_option maxHeartbeats 0 in
theorem dead268 : fits 5 pool268 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool269 : List FTab := [1087,4032,266305,782466,2130440,16531716]

set_option maxHeartbeats 0 in
theorem dead269 : fits 5 pool269 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool270 : List FTab := [1087,258048,270273,532610,1065220,16548360]

set_option maxHeartbeats 0 in
theorem dead270 : fits 5 pool270 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool271 : List FTab := [1087,266305,532610,1068996,2355720,16515072]

set_option maxHeartbeats 0 in
theorem dead271 : fits 5 pool271 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool272 : List FTab := [1087,266305,782466,1068996,2130440,16515072]

set_option maxHeartbeats 0 in
theorem dead272 : fits 5 pool272 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool273 : List FTab := [1087,270273,532610,1065220,2355720,16515072]

set_option maxHeartbeats 0 in
theorem dead273 : fits 5 pool273 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool274 : List FTab := [1087,270273,782466,1065220,2130440,16515072]

set_option maxHeartbeats 0 in
theorem dead274 : fits 5 pool274 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool275 : List FTab := [1599,4032,258048,266305,532610,16531716]

set_option maxHeartbeats 0 in
theorem dead275 : fits 5 pool275 = false :=
  replay_node (cs := [pool23]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead23])

def pool276 : List FTab := [1599,4032,266305,782466,1065220,16515072]

set_option maxHeartbeats 0 in
theorem dead276 : fits 5 pool276 = false :=
  replay_node (cs := [pool23,pool24,pool25]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead23, dead24, dead25])

def pool277 : List FTab := [1599,258048,266305,532610,1068996,16515072]

set_option maxHeartbeats 0 in
theorem dead277 : fits 5 pool277 = false :=
  replay_node (cs := [pool24]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead24])

def pool278 : List FTab := [1599,258048,270273,532610,1065220,16515072]

set_option maxHeartbeats 0 in
theorem dead278 : fits 5 pool278 = false :=
  replay_node (cs := [pool25]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead25])

def pool279 : List FTab := [1727,258048,266305,532610,1065220,16515072]

set_option maxHeartbeats 0 in
theorem dead279 : fits 5 pool279 = false :=
  replay_node (cs := [pool26,pool27]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead26, dead27])

def pool280 : List FTab := [4032,16447,258048,266305,532610,16614936]

set_option maxHeartbeats 0 in
theorem dead280 : fits 5 pool280 = false :=
  replay_node (cs := [pool35]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead35])

def pool281 : List FTab := [4032,16447,266305,532610,2355720,16581648]

set_option maxHeartbeats 0 in
theorem dead281 : fits 5 pool281 = false :=
  replay_node (cs := [pool36]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead36])

def pool282 : List FTab := [4032,16447,266305,532610,4453392,16548360]

set_option maxHeartbeats 0 in
theorem dead282 : fits 5 pool282 = false :=
  replay_node (cs := [pool37]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead37])

def pool283 : List FTab := [4032,16447,266305,532610,6551064,16515072]

set_option maxHeartbeats 0 in
theorem dead283 : fits 5 pool283 = false :=
  replay_node (cs := [pool38]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead38])

def pool284 : List FTab := [4032,16447,266305,782466,6391320,16515072]

set_option maxHeartbeats 0 in
theorem dead284 : fits 5 pool284 = false :=
  replay_node (cs := [pool39]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead39])

def pool285 : List FTab := [4032,20543,266305,532610,2130440,16581648]

set_option maxHeartbeats 0 in
theorem dead285 : fits 5 pool285 = false :=
  replay_node (cs := [pool28,pool40]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead28, dead40])

def pool286 : List FTab := [4032,20543,266305,532610,4260880,16548360]

set_option maxHeartbeats 0 in
theorem dead286 : fits 5 pool286 = false :=
  replay_node (cs := [pool28,pool41]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead28, dead41])

def pool287 : List FTab := [4032,20543,266305,532610,6391320,16515072]

set_option maxHeartbeats 0 in
theorem dead287 : fits 5 pool287 = false :=
  replay_node (cs := [pool28,pool42]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead28, dead42])

def pool288 : List FTab := [4032,258048,266305,532671,1065220,16614975]

set_option maxHeartbeats 0 in
theorem dead288 : fits 5 pool288 = false :=
  replay_node (cs := [pool45]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead45])

def pool289 : List FTab := [4032,258048,266305,532671,1065279,16614936]

set_option maxHeartbeats 0 in
theorem dead289 : fits 5 pool289 = false :=
  replay_node (cs := [pool46]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead46])

def pool290 : List FTab := [4032,258048,266305,532671,6391320,16531775]

set_option maxHeartbeats 0 in
theorem dead290 : fits 5 pool290 = false :=
  replay_node (cs := [pool29]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead29])

def pool291 : List FTab := [4032,258048,266305,532671,6391359,16531716]

set_option maxHeartbeats 0 in
theorem dead291 : fits 5 pool291 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool292 : List FTab := [4032,258048,266367,532610,1065220,16614975]

set_option maxHeartbeats 0 in
theorem dead292 : fits 5 pool292 = false :=
  replay_node (cs := [pool47]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead47])

def pool293 : List FTab := [4032,258048,266367,532610,1065279,16614936]

set_option maxHeartbeats 0 in
theorem dead293 : fits 5 pool293 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool294 : List FTab := [4032,258048,266367,532610,6391320,16531775]

set_option maxHeartbeats 0 in
theorem dead294 : fits 5 pool294 = false :=
  replay_node (cs := [pool30]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead30])

def pool295 : List FTab := [4032,258048,266367,532610,6391359,16531716]

set_option maxHeartbeats 0 in
theorem dead295 : fits 5 pool295 = false :=
  replay_node (cs := [pool31]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead31])

def pool296 : List FTab := [4032,258048,266367,532671,1065220,16614936]

set_option maxHeartbeats 0 in
theorem dead296 : fits 5 pool296 = false :=
  replay_node (cs := [pool48]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead48])

def pool297 : List FTab := [4032,258048,266367,532671,6391320,16531716]

set_option maxHeartbeats 0 in
theorem dead297 : fits 5 pool297 = false :=
  replay_node (cs := [pool32]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead32])

def pool298 : List FTab := [4032,258111,266305,532610,1065279,16614936]

set_option maxHeartbeats 0 in
theorem dead298 : fits 5 pool298 = false :=
  replay_node (cs := [pool49]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead49])

def pool299 : List FTab := [4032,258111,266305,532610,6391320,16531775]

set_option maxHeartbeats 0 in
theorem dead299 : fits 5 pool299 = false :=
  replay_node (cs := [pool29]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead29])

def pool300 : List FTab := [4032,258111,266367,532610,1065220,16614936]

set_option maxHeartbeats 0 in
theorem dead300 : fits 5 pool300 = false :=
  replay_node (cs := [pool50]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead50])

def pool301 : List FTab := [4032,258111,266367,532610,6391320,16531716]

set_option maxHeartbeats 0 in
theorem dead301 : fits 5 pool301 = false :=
  replay_node (cs := [pool32]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead32])

def pool302 : List FTab := [4032,266305,532610,1065279,2355775,16581648]

set_option maxHeartbeats 0 in
theorem dead302 : fits 5 pool302 = false :=
  replay_node (cs := [pool63]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead63])

def pool303 : List FTab := [4032,266305,532610,1065279,4453439,16548360]

set_option maxHeartbeats 0 in
theorem dead303 : fits 5 pool303 = false :=
  replay_node (cs := [pool64]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead64])

def pool304 : List FTab := [4032,266305,532610,1065279,6551103,16515072]

set_option maxHeartbeats 0 in
theorem dead304 : fits 5 pool304 = false :=
  replay_node (cs := [pool51,pool65]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead51, dead65])

def pool305 : List FTab := [4032,266305,532671,1065220,2355720,16581695]

set_option maxHeartbeats 0 in
theorem dead305 : fits 5 pool305 = false :=
  replay_node (cs := [pool66]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead66])

def pool306 : List FTab := [4032,266305,532671,1065220,4453392,16548415]

set_option maxHeartbeats 0 in
theorem dead306 : fits 5 pool306 = false :=
  replay_node (cs := [pool67]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead67])

def pool307 : List FTab := [4032,266305,532671,1065220,6551064,16515135]

set_option maxHeartbeats 0 in
theorem dead307 : fits 5 pool307 = false :=
  replay_node (cs := [pool52,pool68]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead52, dead68])

def pool308 : List FTab := [4032,266305,532671,1065279,2355720,16581648]

set_option maxHeartbeats 0 in
theorem dead308 : fits 5 pool308 = false :=
  replay_node (cs := [pool69]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead69])

def pool309 : List FTab := [4032,266305,532671,1065279,4453392,16548360]

set_option maxHeartbeats 0 in
theorem dead309 : fits 5 pool309 = false :=
  replay_node (cs := [pool70]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead70])

def pool310 : List FTab := [4032,266305,532671,1065279,6551064,16515072]

set_option maxHeartbeats 0 in
theorem dead310 : fits 5 pool310 = false :=
  replay_node (cs := [pool53,pool71]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead53, dead71])

def pool311 : List FTab := [4032,266305,782466,1065279,6391359,16515072]

set_option maxHeartbeats 0 in
theorem dead311 : fits 5 pool311 = false :=
  replay_node (cs := [pool54,pool72]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead54, dead72])

def pool312 : List FTab := [4032,266305,782466,2130495,4260927,16531716]

set_option maxHeartbeats 0 in
theorem dead312 : fits 5 pool312 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool313 : List FTab := [4032,266305,782527,1065220,6391320,16515135]

set_option maxHeartbeats 0 in
theorem dead313 : fits 5 pool313 = false :=
  replay_node (cs := [pool29,pool55,pool73]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead29, dead55, dead73])

def pool314 : List FTab := [4032,266305,782527,1065279,6391320,16515072]

set_option maxHeartbeats 0 in
theorem dead314 : fits 5 pool314 = false :=
  replay_node (cs := [pool29,pool56,pool74]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead29, dead56, dead74])

def pool315 : List FTab := [4032,266305,782527,2130440,4260880,16531775]

set_option maxHeartbeats 0 in
theorem dead315 : fits 5 pool315 = false :=
  replay_node (cs := [pool29]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead29])

def pool316 : List FTab := [4032,266367,532610,1065220,2355720,16581695]

set_option maxHeartbeats 0 in
theorem dead316 : fits 5 pool316 = false :=
  replay_node (cs := [pool75]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead75])

def pool317 : List FTab := [4032,266367,532610,1065220,2355775,16581648]

set_option maxHeartbeats 0 in
theorem dead317 : fits 5 pool317 = false :=
  replay_node (cs := [pool76]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead76])

def pool318 : List FTab := [4032,266367,532610,1065220,4453392,16548415]

set_option maxHeartbeats 0 in
theorem dead318 : fits 5 pool318 = false :=
  replay_node (cs := [pool77]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead77])

def pool319 : List FTab := [4032,266367,532610,1065220,4453439,16548360]

set_option maxHeartbeats 0 in
theorem dead319 : fits 5 pool319 = false :=
  replay_node (cs := [pool78]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead78])

def pool320 : List FTab := [4032,266367,532610,1065220,6551064,16515135]

set_option maxHeartbeats 0 in
theorem dead320 : fits 5 pool320 = false :=
  replay_node (cs := [pool57,pool79]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead57, dead79])

def pool321 : List FTab := [4032,266367,532610,1065220,6551103,16515072]

set_option maxHeartbeats 0 in
theorem dead321 : fits 5 pool321 = false :=
  replay_node (cs := [pool58,pool80]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead58, dead80])

def pool322 : List FTab := [4032,266367,532610,1065279,2355720,16581648]

set_option maxHeartbeats 0 in
theorem dead322 : fits 5 pool322 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool323 : List FTab := [4032,266367,532610,1065279,4453392,16548360]

set_option maxHeartbeats 0 in
theorem dead323 : fits 5 pool323 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool324 : List FTab := [4032,266367,532610,1065279,6551064,16515072]

set_option maxHeartbeats 0 in
theorem dead324 : fits 5 pool324 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool325 : List FTab := [4032,266367,532671,1065220,2355720,16581648]

set_option maxHeartbeats 0 in
theorem dead325 : fits 5 pool325 = false :=
  replay_node (cs := [pool81]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead81])

def pool326 : List FTab := [4032,266367,532671,1065220,4453392,16548360]

set_option maxHeartbeats 0 in
theorem dead326 : fits 5 pool326 = false :=
  replay_node (cs := [pool82]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead82])

def pool327 : List FTab := [4032,266367,532671,1065220,6551064,16515072]

set_option maxHeartbeats 0 in
theorem dead327 : fits 5 pool327 = false :=
  replay_node (cs := [pool59,pool83]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead59, dead83])

def pool328 : List FTab := [4032,266367,782466,1065220,6391320,16515135]

set_option maxHeartbeats 0 in
theorem dead328 : fits 5 pool328 = false :=
  replay_node (cs := [pool30,pool60,pool84]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead30, dead60, dead84])

def pool329 : List FTab := [4032,266367,782466,1065220,6391359,16515072]

set_option maxHeartbeats 0 in
theorem dead329 : fits 5 pool329 = false :=
  replay_node (cs := [pool31,pool61,pool85]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead31, dead61, dead85])

def pool330 : List FTab := [4032,266367,782466,1065279,6391320,16515072]

set_option maxHeartbeats 0 in
theorem dead330 : fits 5 pool330 = false :=
  replay_node (cs := [pool30]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead30])

def pool331 : List FTab := [4032,266367,782466,2130440,4260880,16531775]

set_option maxHeartbeats 0 in
theorem dead331 : fits 5 pool331 = false :=
  replay_node (cs := [pool30]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead30])

def pool332 : List FTab := [4032,266367,782466,2130440,4260927,16531716]

set_option maxHeartbeats 0 in
theorem dead332 : fits 5 pool332 = false :=
  replay_node (cs := [pool31]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead31])

def pool333 : List FTab := [4032,266367,782466,2130495,4260880,16531716]

set_option maxHeartbeats 0 in
theorem dead333 : fits 5 pool333 = false :=
  replay_node (cs := [pool31]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead31])

def pool334 : List FTab := [4032,266367,782527,1065220,6391320,16515072]

set_option maxHeartbeats 0 in
theorem dead334 : fits 5 pool334 = false :=
  replay_node (cs := [pool32,pool62,pool86]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead32, dead62, dead86])

def pool335 : List FTab := [4032,266367,782527,2130440,4260880,16531716]

set_option maxHeartbeats 0 in
theorem dead335 : fits 5 pool335 = false :=
  replay_node (cs := [pool32]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead32])

def pool336 : List FTab := [4095,258048,266305,532610,1065220,16614975]

set_option maxHeartbeats 0 in
theorem dead336 : fits 5 pool336 = false :=
  replay_node (cs := [pool47]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead47])

def pool337 : List FTab := [4095,258048,266305,532610,6391359,16531716]

set_option maxHeartbeats 0 in
theorem dead337 : fits 5 pool337 = false :=
  replay_node (cs := [pool33]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead33])

def pool338 : List FTab := [4095,258048,266305,532671,1065220,16614936]

set_option maxHeartbeats 0 in
theorem dead338 : fits 5 pool338 = false :=
  replay_node (cs := [pool48]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead48])

def pool339 : List FTab := [4095,258048,266305,532671,6391320,16531716]

set_option maxHeartbeats 0 in
theorem dead339 : fits 5 pool339 = false :=
  replay_node (cs := [pool34]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead34])

def pool340 : List FTab := [4095,258111,266305,532610,1065220,16614936]

set_option maxHeartbeats 0 in
theorem dead340 : fits 5 pool340 = false :=
  replay_node (cs := [pool50]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead50])

def pool341 : List FTab := [4095,258111,266305,532610,6391320,16531716]

set_option maxHeartbeats 0 in
theorem dead341 : fits 5 pool341 = false :=
  replay_node (cs := [pool34]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead34])

def pool342 : List FTab := [4095,266305,532610,1065220,2355720,16581695]

set_option maxHeartbeats 0 in
theorem dead342 : fits 5 pool342 = false :=
  replay_node (cs := [pool75]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead75])

def pool343 : List FTab := [4095,266305,532610,1065220,2355775,16581648]

set_option maxHeartbeats 0 in
theorem dead343 : fits 5 pool343 = false :=
  replay_node (cs := [pool76]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead76])

def pool344 : List FTab := [4095,266305,532610,1065220,4453392,16548415]

set_option maxHeartbeats 0 in
theorem dead344 : fits 5 pool344 = false :=
  replay_node (cs := [pool77]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead77])

def pool345 : List FTab := [4095,266305,532610,1065220,4453439,16548360]

set_option maxHeartbeats 0 in
theorem dead345 : fits 5 pool345 = false :=
  replay_node (cs := [pool78]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead78])

def pool346 : List FTab := [4095,266305,532610,1065220,6551064,16515135]

set_option maxHeartbeats 0 in
theorem dead346 : fits 5 pool346 = false :=
  replay_node (cs := [pool79]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead79])

def pool347 : List FTab := [4095,266305,532610,1065220,6551103,16515072]

set_option maxHeartbeats 0 in
theorem dead347 : fits 5 pool347 = false :=
  replay_node (cs := [pool51,pool80]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead51, dead80])

def pool348 : List FTab := [4095,266305,532671,1065220,2355720,16581648]

set_option maxHeartbeats 0 in
theorem dead348 : fits 5 pool348 = false :=
  replay_node (cs := [pool81]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead81])

def pool349 : List FTab := [4095,266305,532671,1065220,4453392,16548360]

set_option maxHeartbeats 0 in
theorem dead349 : fits 5 pool349 = false :=
  replay_node (cs := [pool82]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead82])

def pool350 : List FTab := [4095,266305,532671,1065220,6551064,16515072]

set_option maxHeartbeats 0 in
theorem dead350 : fits 5 pool350 = false :=
  replay_node (cs := [pool53,pool83]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead53, dead83])

def pool351 : List FTab := [4095,266305,782466,1065220,6391320,16515135]

set_option maxHeartbeats 0 in
theorem dead351 : fits 5 pool351 = false :=
  replay_node (cs := [pool84]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead84])

def pool352 : List FTab := [4095,266305,782466,1065220,6391359,16515072]

set_option maxHeartbeats 0 in
theorem dead352 : fits 5 pool352 = false :=
  replay_node (cs := [pool33,pool54,pool85]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead33, dead54, dead85])

def pool353 : List FTab := [4095,266305,782466,2130440,4260927,16531716]

set_option maxHeartbeats 0 in
theorem dead353 : fits 5 pool353 = false :=
  replay_node (cs := [pool33]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead33])

def pool354 : List FTab := [4095,266305,782466,2130495,4260880,16531716]

set_option maxHeartbeats 0 in
theorem dead354 : fits 5 pool354 = false :=
  replay_node (cs := [pool33]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead33])

def pool355 : List FTab := [4095,266305,782527,1065220,6391320,16515072]

set_option maxHeartbeats 0 in
theorem dead355 : fits 5 pool355 = false :=
  replay_node (cs := [pool34,pool56,pool86]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead34, dead56, dead86])

def pool356 : List FTab := [4095,266305,782527,2130440,4260880,16531716]

set_option maxHeartbeats 0 in
theorem dead356 : fits 5 pool356 = false :=
  replay_node (cs := [pool34]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead34])

def pool357 : List FTab := [16447,258048,270273,532610,2130440,16581648]

set_option maxHeartbeats 0 in
theorem dead357 : fits 5 pool357 = false :=
  replay_node (cs := [pool35,pool36]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead35, dead36])

def pool358 : List FTab := [16447,258048,270273,532610,4260880,16548360]

set_option maxHeartbeats 0 in
theorem dead358 : fits 5 pool358 = false :=
  replay_node (cs := [pool35,pool37]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead35, dead37])

def pool359 : List FTab := [16447,258048,270273,532610,6391320,16515072]

set_option maxHeartbeats 0 in
theorem dead359 : fits 5 pool359 = false :=
  replay_node (cs := [pool35,pool38,pool39]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead35, dead38, dead39])

def pool360 : List FTab := [16447,270273,532610,2130440,4453392,16515072]

set_option maxHeartbeats 0 in
theorem dead360 : fits 5 pool360 = false :=
  replay_node (cs := [pool37,pool38]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead37, dead38])

def pool361 : List FTab := [16447,270273,532610,2355720,4260880,16515072]

set_option maxHeartbeats 0 in
theorem dead361 : fits 5 pool361 = false :=
  replay_node (cs := [pool36,pool38]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead36, dead38])

def pool362 : List FTab := [16447,270273,782466,2130440,4260880,16515072]

set_option maxHeartbeats 0 in
theorem dead362 : fits 5 pool362 = false :=
  replay_node (cs := [pool39]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead39])

def pool363 : List FTab := [20543,270273,532610,2130440,4260880,16515072]

set_option maxHeartbeats 0 in
theorem dead363 : fits 5 pool363 = false :=
  replay_node (cs := [pool40,pool41,pool42]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead40, dead41, dead42])

def pool364 : List FTab := [258048,266305,532610,1069055,6391359,16515072]

set_option maxHeartbeats 0 in
theorem dead364 : fits 5 pool364 = false :=
  replay_node (cs := [pool51,pool54]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead51, dead54])

def pool365 : List FTab := [258048,266305,532671,1068996,6391320,16515135]

set_option maxHeartbeats 0 in
theorem dead365 : fits 5 pool365 = false :=
  replay_node (cs := [pool52,pool55]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead52, dead55])

def pool366 : List FTab := [258048,266305,532671,1068996,6391359,16515072]

set_option maxHeartbeats 0 in
theorem dead366 : fits 5 pool366 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool367 : List FTab := [258048,266305,532671,1069055,6391320,16515072]

set_option maxHeartbeats 0 in
theorem dead367 : fits 5 pool367 = false :=
  replay_node (cs := [pool53,pool56]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead53, dead56])

def pool368 : List FTab := [258048,266367,532610,1068996,6391320,16515135]

set_option maxHeartbeats 0 in
theorem dead368 : fits 5 pool368 = false :=
  replay_node (cs := [pool57,pool60]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead57, dead60])

def pool369 : List FTab := [258048,266367,532610,1068996,6391359,16515072]

set_option maxHeartbeats 0 in
theorem dead369 : fits 5 pool369 = false :=
  replay_node (cs := [pool58,pool61]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead58, dead61])

def pool370 : List FTab := [258048,266367,532671,1068996,6391320,16515072]

set_option maxHeartbeats 0 in
theorem dead370 : fits 5 pool370 = false :=
  replay_node (cs := [pool59,pool62]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead59, dead62])

def pool371 : List FTab := [258048,270273,532610,1065279,2130495,16581648]

set_option maxHeartbeats 0 in
theorem dead371 : fits 5 pool371 = false :=
  replay_node (cs := [pool63]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead63])

def pool372 : List FTab := [258048,270273,532610,1065279,4260927,16548360]

set_option maxHeartbeats 0 in
theorem dead372 : fits 5 pool372 = false :=
  replay_node (cs := [pool64]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead64])

def pool373 : List FTab := [258048,270273,532610,1065279,6391359,16515072]

set_option maxHeartbeats 0 in
theorem dead373 : fits 5 pool373 = false :=
  replay_node (cs := [pool65,pool72]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead65, dead72])

def pool374 : List FTab := [258048,270273,532671,1065220,2130440,16581695]

set_option maxHeartbeats 0 in
theorem dead374 : fits 5 pool374 = false :=
  replay_node (cs := [pool45,pool66]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead45, dead66])

def pool375 : List FTab := [258048,270273,532671,1065220,2130495,16581648]

set_option maxHeartbeats 0 in
theorem dead375 : fits 5 pool375 = false :=
  replay_node (cs := [pool45]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead45])

def pool376 : List FTab := [258048,270273,532671,1065220,4260880,16548415]

set_option maxHeartbeats 0 in
theorem dead376 : fits 5 pool376 = false :=
  replay_node (cs := [pool45,pool67]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead45, dead67])

def pool377 : List FTab := [258048,270273,532671,1065220,4260927,16548360]

set_option maxHeartbeats 0 in
theorem dead377 : fits 5 pool377 = false :=
  replay_node (cs := [pool45]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead45])

def pool378 : List FTab := [258048,270273,532671,1065220,6391320,16515135]

set_option maxHeartbeats 0 in
theorem dead378 : fits 5 pool378 = false :=
  replay_node (cs := [pool45,pool68,pool73]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead45, dead68, dead73])

def pool379 : List FTab := [258048,270273,532671,1065220,6391359,16515072]

set_option maxHeartbeats 0 in
theorem dead379 : fits 5 pool379 = false :=
  replay_node (cs := [pool45]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead45])

def pool380 : List FTab := [258048,270273,532671,1065279,2130440,16581648]

set_option maxHeartbeats 0 in
theorem dead380 : fits 5 pool380 = false :=
  replay_node (cs := [pool46,pool69]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead46, dead69])

def pool381 : List FTab := [258048,270273,532671,1065279,4260880,16548360]

set_option maxHeartbeats 0 in
theorem dead381 : fits 5 pool381 = false :=
  replay_node (cs := [pool46,pool70]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead46, dead70])

def pool382 : List FTab := [258048,270273,532671,1065279,6391320,16515072]

set_option maxHeartbeats 0 in
theorem dead382 : fits 5 pool382 = false :=
  replay_node (cs := [pool46,pool71,pool74]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead46, dead71, dead74])

def pool383 : List FTab := [258048,270335,532610,1065220,2130440,16581695]

set_option maxHeartbeats 0 in
theorem dead383 : fits 5 pool383 = false :=
  replay_node (cs := [pool47,pool75]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead47, dead75])

def pool384 : List FTab := [258048,270335,532610,1065220,2130495,16581648]

set_option maxHeartbeats 0 in
theorem dead384 : fits 5 pool384 = false :=
  replay_node (cs := [pool47,pool76]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead47, dead76])

def pool385 : List FTab := [258048,270335,532610,1065220,4260880,16548415]

set_option maxHeartbeats 0 in
theorem dead385 : fits 5 pool385 = false :=
  replay_node (cs := [pool47,pool77]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead47, dead77])

def pool386 : List FTab := [258048,270335,532610,1065220,4260927,16548360]

set_option maxHeartbeats 0 in
theorem dead386 : fits 5 pool386 = false :=
  replay_node (cs := [pool47,pool78]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead47, dead78])

def pool387 : List FTab := [258048,270335,532610,1065220,6391320,16515135]

set_option maxHeartbeats 0 in
theorem dead387 : fits 5 pool387 = false :=
  replay_node (cs := [pool47,pool79,pool84]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead47, dead79, dead84])

def pool388 : List FTab := [258048,270335,532610,1065220,6391359,16515072]

set_option maxHeartbeats 0 in
theorem dead388 : fits 5 pool388 = false :=
  replay_node (cs := [pool47,pool80,pool85]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead47, dead80, dead85])

def pool389 : List FTab := [258048,270335,532671,1065220,2130440,16581648]

set_option maxHeartbeats 0 in
theorem dead389 : fits 5 pool389 = false :=
  replay_node (cs := [pool48,pool81]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead48, dead81])

def pool390 : List FTab := [258048,270335,532671,1065220,4260880,16548360]

set_option maxHeartbeats 0 in
theorem dead390 : fits 5 pool390 = false :=
  replay_node (cs := [pool48,pool82]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead48, dead82])

def pool391 : List FTab := [258048,270335,532671,1065220,6391320,16515072]

set_option maxHeartbeats 0 in
theorem dead391 : fits 5 pool391 = false :=
  replay_node (cs := [pool48,pool83,pool86]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead48, dead83, dead86])

def pool392 : List FTab := [258111,266305,532610,1068996,6391320,16515135]

set_option maxHeartbeats 0 in
theorem dead392 : fits 5 pool392 = false :=
  replay_node (cs := [pool55]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead55])

def pool393 : List FTab := [258111,266305,532610,1069055,6391320,16515072]

set_option maxHeartbeats 0 in
theorem dead393 : fits 5 pool393 = false :=
  replay_node (cs := [pool51,pool56]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead51, dead56])

def pool394 : List FTab := [258111,266367,532610,1068996,6391320,16515072]

set_option maxHeartbeats 0 in
theorem dead394 : fits 5 pool394 = false :=
  replay_node (cs := [pool58,pool62]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead58, dead62])

def pool395 : List FTab := [258111,270273,532610,1065220,6391320,16515135]

set_option maxHeartbeats 0 in
theorem dead395 : fits 5 pool395 = false :=
  replay_node (cs := [pool73]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead73])

def pool396 : List FTab := [258111,270273,532610,1065279,2130440,16581648]

set_option maxHeartbeats 0 in
theorem dead396 : fits 5 pool396 = false :=
  replay_node (cs := [pool49,pool63]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead49, dead63])

def pool397 : List FTab := [258111,270273,532610,1065279,4260880,16548360]

set_option maxHeartbeats 0 in
theorem dead397 : fits 5 pool397 = false :=
  replay_node (cs := [pool49,pool64]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead49, dead64])

def pool398 : List FTab := [258111,270273,532610,1065279,6391320,16515072]

set_option maxHeartbeats 0 in
theorem dead398 : fits 5 pool398 = false :=
  replay_node (cs := [pool49,pool65,pool74]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead49, dead65, dead74])

def pool399 : List FTab := [258111,270335,532610,1065220,2130440,16581648]

set_option maxHeartbeats 0 in
theorem dead399 : fits 5 pool399 = false :=
  replay_node (cs := [pool50,pool76]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead50, dead76])

def pool400 : List FTab := [258111,270335,532610,1065220,4260880,16548360]

set_option maxHeartbeats 0 in
theorem dead400 : fits 5 pool400 = false :=
  replay_node (cs := [pool50,pool78]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead50, dead78])

def pool401 : List FTab := [258111,270335,532610,1065220,6391320,16515072]

set_option maxHeartbeats 0 in
theorem dead401 : fits 5 pool401 = false :=
  replay_node (cs := [pool50,pool80,pool86]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead50, dead80, dead86])

def pool402 : List FTab := [266305,532610,1069055,2130440,4453439,16515072]

set_option maxHeartbeats 0 in
theorem dead402 : fits 5 pool402 = false :=
  replay_node (cs := [pool51]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead51])

def pool403 : List FTab := [266305,532610,1069055,2130495,4453392,16515072]

set_option maxHeartbeats 0 in
theorem dead403 : fits 5 pool403 = false :=
  replay_node (cs := [pool51]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead51])

def pool404 : List FTab := [266305,532610,1069055,2355720,4260927,16515072]

set_option maxHeartbeats 0 in
theorem dead404 : fits 5 pool404 = false :=
  replay_node (cs := [pool51]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead51])

def pool405 : List FTab := [266305,532610,1069055,2355775,4260880,16515072]

set_option maxHeartbeats 0 in
theorem dead405 : fits 5 pool405 = false :=
  replay_node (cs := [pool51]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead51])

def pool406 : List FTab := [266305,532671,1068996,2130440,4453392,16515135]

set_option maxHeartbeats 0 in
theorem dead406 : fits 5 pool406 = false :=
  replay_node (cs := [pool52]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead52])

def pool407 : List FTab := [266305,532671,1068996,2130495,4453392,16515072]

set_option maxHeartbeats 0 in
theorem dead407 : fits 5 pool407 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool408 : List FTab := [266305,532671,1068996,2355720,4260880,16515135]

set_option maxHeartbeats 0 in
theorem dead408 : fits 5 pool408 = false :=
  replay_node (cs := [pool52]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead52])

def pool409 : List FTab := [266305,532671,1068996,2355720,4260927,16515072]

set_option maxHeartbeats 0 in
theorem dead409 : fits 5 pool409 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool410 : List FTab := [266305,532671,1069055,2130440,4453392,16515072]

set_option maxHeartbeats 0 in
theorem dead410 : fits 5 pool410 = false :=
  replay_node (cs := [pool53]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead53])

def pool411 : List FTab := [266305,532671,1069055,2355720,4260880,16515072]

set_option maxHeartbeats 0 in
theorem dead411 : fits 5 pool411 = false :=
  replay_node (cs := [pool53]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead53])

def pool412 : List FTab := [266305,782466,1068996,2130495,4260927,16515072]

set_option maxHeartbeats 0 in
theorem dead412 : fits 5 pool412 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool413 : List FTab := [266305,782466,1069055,2130440,4260927,16515072]

set_option maxHeartbeats 0 in
theorem dead413 : fits 5 pool413 = false :=
  replay_node (cs := [pool54]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead54])

def pool414 : List FTab := [266305,782466,1069055,2130495,4260880,16515072]

set_option maxHeartbeats 0 in
theorem dead414 : fits 5 pool414 = false :=
  replay_node (cs := [pool54]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead54])

def pool415 : List FTab := [266305,782527,1068996,2130440,4260880,16515135]

set_option maxHeartbeats 0 in
theorem dead415 : fits 5 pool415 = false :=
  replay_node (cs := [pool55]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead55])

def pool416 : List FTab := [266305,782527,1069055,2130440,4260880,16515072]

set_option maxHeartbeats 0 in
theorem dead416 : fits 5 pool416 = false :=
  replay_node (cs := [pool56]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead56])

def pool417 : List FTab := [266367,532610,1068996,2130440,4453392,16515135]

set_option maxHeartbeats 0 in
theorem dead417 : fits 5 pool417 = false :=
  replay_node (cs := [pool57]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead57])

def pool418 : List FTab := [266367,532610,1068996,2130440,4453439,16515072]

set_option maxHeartbeats 0 in
theorem dead418 : fits 5 pool418 = false :=
  replay_node (cs := [pool58]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead58])

def pool419 : List FTab := [266367,532610,1068996,2130495,4453392,16515072]

set_option maxHeartbeats 0 in
theorem dead419 : fits 5 pool419 = false :=
  replay_node (cs := [pool58]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead58])

def pool420 : List FTab := [266367,532610,1068996,2355720,4260880,16515135]

set_option maxHeartbeats 0 in
theorem dead420 : fits 5 pool420 = false :=
  replay_node (cs := [pool57]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead57])

def pool421 : List FTab := [266367,532610,1068996,2355720,4260927,16515072]

set_option maxHeartbeats 0 in
theorem dead421 : fits 5 pool421 = false :=
  replay_node (cs := [pool58]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead58])

def pool422 : List FTab := [266367,532610,1068996,2355775,4260880,16515072]

set_option maxHeartbeats 0 in
theorem dead422 : fits 5 pool422 = false :=
  replay_node (cs := [pool58]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead58])

def pool423 : List FTab := [266367,532671,1068996,2130440,4453392,16515072]

set_option maxHeartbeats 0 in
theorem dead423 : fits 5 pool423 = false :=
  replay_node (cs := [pool59]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead59])

def pool424 : List FTab := [266367,532671,1068996,2355720,4260880,16515072]

set_option maxHeartbeats 0 in
theorem dead424 : fits 5 pool424 = false :=
  replay_node (cs := [pool59]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead59])

def pool425 : List FTab := [266367,782466,1068996,2130440,4260880,16515135]

set_option maxHeartbeats 0 in
theorem dead425 : fits 5 pool425 = false :=
  replay_node (cs := [pool60]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead60])

def pool426 : List FTab := [266367,782466,1068996,2130440,4260927,16515072]

set_option maxHeartbeats 0 in
theorem dead426 : fits 5 pool426 = false :=
  replay_node (cs := [pool61]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead61])

def pool427 : List FTab := [266367,782466,1068996,2130495,4260880,16515072]

set_option maxHeartbeats 0 in
theorem dead427 : fits 5 pool427 = false :=
  replay_node (cs := [pool61]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead61])

def pool428 : List FTab := [266367,782527,1068996,2130440,4260880,16515072]

set_option maxHeartbeats 0 in
theorem dead428 : fits 5 pool428 = false :=
  replay_node (cs := [pool62]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead62])

def pool429 : List FTab := [270273,532610,1065279,2130440,4453439,16515072]

set_option maxHeartbeats 0 in
theorem dead429 : fits 5 pool429 = false :=
  replay_node (cs := [pool64,pool65]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead64, dead65])

def pool430 : List FTab := [270273,532610,1065279,2130495,4453392,16515072]

set_option maxHeartbeats 0 in
theorem dead430 : fits 5 pool430 = false :=
  replay_node (cs := [pool65]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead65])

def pool431 : List FTab := [270273,532610,1065279,2355720,4260927,16515072]

set_option maxHeartbeats 0 in
theorem dead431 : fits 5 pool431 = false :=
  replay_node (cs := [pool65]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead65])

def pool432 : List FTab := [270273,532610,1065279,2355775,4260880,16515072]

set_option maxHeartbeats 0 in
theorem dead432 : fits 5 pool432 = false :=
  replay_node (cs := [pool63,pool65]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead63, dead65])

def pool433 : List FTab := [270273,532671,1065220,2130440,4453392,16515135]

set_option maxHeartbeats 0 in
theorem dead433 : fits 5 pool433 = false :=
  replay_node (cs := [pool67,pool68]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead67, dead68])

def pool434 : List FTab := [270273,532671,1065220,2130495,4453392,16515072]

set_option maxHeartbeats 0 in
theorem dead434 : fits 5 pool434 = false :=
  replay_node (cs := [pool67]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead67])

def pool435 : List FTab := [270273,532671,1065220,2355720,4260880,16515135]

set_option maxHeartbeats 0 in
theorem dead435 : fits 5 pool435 = false :=
  replay_node (cs := [pool66,pool68]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead66, dead68])

def pool436 : List FTab := [270273,532671,1065220,2355720,4260927,16515072]

set_option maxHeartbeats 0 in
theorem dead436 : fits 5 pool436 = false :=
  replay_node (cs := [pool66]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead66])

def pool437 : List FTab := [270273,532671,1065279,2130440,4453392,16515072]

set_option maxHeartbeats 0 in
theorem dead437 : fits 5 pool437 = false :=
  replay_node (cs := [pool70,pool71]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead70, dead71])

def pool438 : List FTab := [270273,532671,1065279,2355720,4260880,16515072]

set_option maxHeartbeats 0 in
theorem dead438 : fits 5 pool438 = false :=
  replay_node (cs := [pool69,pool71]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead69, dead71])

def pool439 : List FTab := [270273,782466,1065220,2130495,4260927,16515072]

set_option maxHeartbeats 0 in
theorem dead439 : fits 5 pool439 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool440 : List FTab := [270273,782466,1065279,2130440,4260927,16515072]

set_option maxHeartbeats 0 in
theorem dead440 : fits 5 pool440 = false :=
  replay_node (cs := [pool72]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead72])

def pool441 : List FTab := [270273,782466,1065279,2130495,4260880,16515072]

set_option maxHeartbeats 0 in
theorem dead441 : fits 5 pool441 = false :=
  replay_node (cs := [pool72]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead72])

def pool442 : List FTab := [270273,782527,1065220,2130440,4260880,16515135]

set_option maxHeartbeats 0 in
theorem dead442 : fits 5 pool442 = false :=
  replay_node (cs := [pool73]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead73])

def pool443 : List FTab := [270273,782527,1065279,2130440,4260880,16515072]

set_option maxHeartbeats 0 in
theorem dead443 : fits 5 pool443 = false :=
  replay_node (cs := [pool74]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead74])

def pool444 : List FTab := [270335,532610,1065220,2130440,4453392,16515135]

set_option maxHeartbeats 0 in
theorem dead444 : fits 5 pool444 = false :=
  replay_node (cs := [pool77,pool79]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead77, dead79])

def pool445 : List FTab := [270335,532610,1065220,2130440,4453439,16515072]

set_option maxHeartbeats 0 in
theorem dead445 : fits 5 pool445 = false :=
  replay_node (cs := [pool78,pool80]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead78, dead80])

def pool446 : List FTab := [270335,532610,1065220,2130495,4453392,16515072]

set_option maxHeartbeats 0 in
theorem dead446 : fits 5 pool446 = false :=
  replay_node (cs := [pool77,pool80]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead77, dead80])

def pool447 : List FTab := [270335,532610,1065220,2355720,4260880,16515135]

set_option maxHeartbeats 0 in
theorem dead447 : fits 5 pool447 = false :=
  replay_node (cs := [pool75,pool79]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead75, dead79])

def pool448 : List FTab := [270335,532610,1065220,2355720,4260927,16515072]

set_option maxHeartbeats 0 in
theorem dead448 : fits 5 pool448 = false :=
  replay_node (cs := [pool75,pool80]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead75, dead80])

def pool449 : List FTab := [270335,532610,1065220,2355775,4260880,16515072]

set_option maxHeartbeats 0 in
theorem dead449 : fits 5 pool449 = false :=
  replay_node (cs := [pool76,pool80]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead76, dead80])

def pool450 : List FTab := [270335,532671,1065220,2130440,4453392,16515072]

set_option maxHeartbeats 0 in
theorem dead450 : fits 5 pool450 = false :=
  replay_node (cs := [pool82,pool83]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead82, dead83])

def pool451 : List FTab := [270335,532671,1065220,2355720,4260880,16515072]

set_option maxHeartbeats 0 in
theorem dead451 : fits 5 pool451 = false :=
  replay_node (cs := [pool81,pool83]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead81, dead83])

def pool452 : List FTab := [270335,782466,1065220,2130440,4260880,16515135]

set_option maxHeartbeats 0 in
theorem dead452 : fits 5 pool452 = false :=
  replay_node (cs := [pool84]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead84])

def pool453 : List FTab := [270335,782466,1065220,2130440,4260927,16515072]

set_option maxHeartbeats 0 in
theorem dead453 : fits 5 pool453 = false :=
  replay_node (cs := [pool85]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead85])

def pool454 : List FTab := [270335,782466,1065220,2130495,4260880,16515072]

set_option maxHeartbeats 0 in
theorem dead454 : fits 5 pool454 = false :=
  replay_node (cs := [pool85]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead85])

def pool455 : List FTab := [270335,782527,1065220,2130440,4260880,16515072]

set_option maxHeartbeats 0 in
theorem dead455 : fits 5 pool455 = false :=
  replay_node (cs := [pool86]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead86])

def pool456 : List FTab := [0,63,4032,266305,782466,6391320,16531716]

set_option maxHeartbeats 0 in
theorem dead456 : fits 6 pool456 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool457 : List FTab := [0,63,258048,270273,532610,1065220,16614936]

set_option maxHeartbeats 0 in
theorem dead457 : fits 6 pool457 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool458 : List FTab := [0,63,266305,532610,1068996,6551064,16515072]

set_option maxHeartbeats 0 in
theorem dead458 : fits 6 pool458 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool459 : List FTab := [0,63,266305,782466,1068996,6391320,16515072]

set_option maxHeartbeats 0 in
theorem dead459 : fits 6 pool459 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool460 : List FTab := [0,63,270273,532610,1065220,2355720,16581648]

set_option maxHeartbeats 0 in
theorem dead460 : fits 6 pool460 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool461 : List FTab := [0,63,270273,532610,1065220,4453392,16548360]

set_option maxHeartbeats 0 in
theorem dead461 : fits 6 pool461 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool462 : List FTab := [0,63,270273,532610,1065220,6551064,16515072]

set_option maxHeartbeats 0 in
theorem dead462 : fits 6 pool462 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool463 : List FTab := [0,63,270273,782466,1065220,6391320,16515072]

set_option maxHeartbeats 0 in
theorem dead463 : fits 6 pool463 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool464 : List FTab := [63,512,4032,266305,782466,4260880,16531716]

set_option maxHeartbeats 0 in
theorem dead464 : fits 6 pool464 = false :=
  replay_node (cs := [pool98,pool107,pool263]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead98, dead107, dead263])

def pool465 : List FTab := [63,512,258048,270273,532610,1065220,16581648]

set_option maxHeartbeats 0 in
theorem dead465 : fits 6 pool465 = false :=
  replay_node (cs := [pool135,pool145,pool153,pool264]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead135, dead145, dead153, dead264])

def pool466 : List FTab := [63,512,266305,532610,1068996,4453392,16515072]

set_option maxHeartbeats 0 in
theorem dead466 : fits 6 pool466 = false :=
  replay_node (cs := [pool159,pool172,pool265]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead159, dead172, dead265])

def pool467 : List FTab := [63,512,266305,782466,1068996,4260880,16515072]

set_option maxHeartbeats 0 in
theorem dead467 : fits 6 pool467 = false :=
  replay_node (cs := [pool175,pool185,pool266]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead175, dead185, dead266])

def pool468 : List FTab := [63,512,270273,532610,1065220,4453392,16515072]

set_option maxHeartbeats 0 in
theorem dead468 : fits 6 pool468 = false :=
  replay_node (cs := [pool199,pool203,pool227,pool267]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead199, dead203, dead227, dead267])

def pool469 : List FTab := [63,512,270273,782466,1065220,4260880,16515072]

set_option maxHeartbeats 0 in
theorem dead469 : fits 6 pool469 = false :=
  replay_node (cs := [pool232,pool233,pool251,pool268]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead232, dead233, dead251, dead268])

def pool470 : List FTab := [63,1024,4032,266305,782466,2130440,16531716]

set_option maxHeartbeats 0 in
theorem dead470 : fits 6 pool470 = false :=
  replay_node (cs := [pool97,pool108,pool269]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead97, dead108, dead269])

def pool471 : List FTab := [63,1024,258048,270273,532610,1065220,16548360]

set_option maxHeartbeats 0 in
theorem dead471 : fits 6 pool471 = false :=
  replay_node (cs := [pool134,pool146,pool154,pool270]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead134, dead146, dead154, dead270])

def pool472 : List FTab := [63,1024,266305,532610,1068996,2355720,16515072]

set_option maxHeartbeats 0 in
theorem dead472 : fits 6 pool472 = false :=
  replay_node (cs := [pool158,pool173,pool271]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead158, dead173, dead271])

def pool473 : List FTab := [63,1024,266305,782466,1068996,2130440,16515072]

set_option maxHeartbeats 0 in
theorem dead473 : fits 6 pool473 = false :=
  replay_node (cs := [pool174,pool186,pool272]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead174, dead186, dead272])

def pool474 : List FTab := [63,1024,270273,532610,1065220,2355720,16515072]

set_option maxHeartbeats 0 in
theorem dead474 : fits 6 pool474 = false :=
  replay_node (cs := [pool193,pool197,pool228,pool273]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead193, dead197, dead228, dead273])

def pool475 : List FTab := [63,1024,270273,782466,1065220,2130440,16515072]

set_option maxHeartbeats 0 in
theorem dead475 : fits 6 pool475 = false :=
  replay_node (cs := [pool229,pool230,pool252,pool274]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead229, dead230, dead252, dead274])

def pool476 : List FTab := [63,1536,4032,258048,266305,532610,16531716]

set_option maxHeartbeats 0 in
theorem dead476 : fits 6 pool476 = false :=
  replay_node (cs := [pool87,pool93,pool95,pool275]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead87, dead93, dead95, dead275])

def pool477 : List FTab := [63,1536,4032,266305,782466,1065220,16515072]

set_option maxHeartbeats 0 in
theorem dead477 : fits 6 pool477 = false :=
  replay_node (cs := [pool87,pool88,pool89,pool96,pool109,pool276]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead87, dead88, dead89, dead96, dead109, dead276])

def pool478 : List FTab := [63,1536,258048,266305,532610,1068996,16515072]

set_option maxHeartbeats 0 in
theorem dead478 : fits 6 pool478 = false :=
  replay_node (cs := [pool88,pool132,pool155,pool277]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead88, dead132, dead155, dead277])

def pool479 : List FTab := [63,1536,258048,270273,532610,1065220,16515072]

set_option maxHeartbeats 0 in
theorem dead479 : fits 6 pool479 = false :=
  replay_node (cs := [pool89,pool133,pool147,pool156,pool278]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead89, dead133, dead147, dead156, dead278])

def pool480 : List FTab := [63,1664,258048,266305,532610,1065220,16515072]

set_option maxHeartbeats 0 in
theorem dead480 : fits 6 pool480 = false :=
  replay_node (cs := [pool90,pool91,pool279]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead90, dead91, dead279])

def pool481 : List FTab := [63,4032,16384,258048,266305,532610,16614936]

set_option maxHeartbeats 0 in
theorem dead481 : fits 6 pool481 = false :=
  replay_node (cs := [pool94,pool117,pool122,pool280]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead94, dead117, dead122, dead280])

def pool482 : List FTab := [63,4032,16384,266305,532610,2355720,16581648]

set_option maxHeartbeats 0 in
theorem dead482 : fits 6 pool482 = false :=
  replay_node (cs := [pool112,pool118,pool123,pool281]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead112, dead118, dead123, dead281])

def pool483 : List FTab := [63,4032,16384,266305,532610,4453392,16548360]

set_option maxHeartbeats 0 in
theorem dead483 : fits 6 pool483 = false :=
  replay_node (cs := [pool113,pool119,pool124,pool282]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead113, dead119, dead124, dead282])

def pool484 : List FTab := [63,4032,16384,266305,532610,6551064,16515072]

set_option maxHeartbeats 0 in
theorem dead484 : fits 6 pool484 = false :=
  replay_node (cs := [pool114,pool120,pool125,pool283]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead114, dead120, dead125, dead283])

def pool485 : List FTab := [63,4032,16384,266305,782466,6391320,16515072]

set_option maxHeartbeats 0 in
theorem dead485 : fits 6 pool485 = false :=
  replay_node (cs := [pool99,pool115,pool121,pool126,pool284]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead99, dead115, dead121, dead126, dead284])

def pool486 : List FTab := [63,4032,20480,266305,532610,2130440,16581648]

set_option maxHeartbeats 0 in
theorem dead486 : fits 6 pool486 = false :=
  replay_node (cs := [pool92,pool127,pool285]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead92, dead127, dead285])

def pool487 : List FTab := [63,4032,20480,266305,532610,4260880,16548360]

set_option maxHeartbeats 0 in
theorem dead487 : fits 6 pool487 = false :=
  replay_node (cs := [pool92,pool128,pool286]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead92, dead128, dead286])

def pool488 : List FTab := [63,4032,20480,266305,532610,6391320,16515072]

set_option maxHeartbeats 0 in
theorem dead488 : fits 6 pool488 = false :=
  replay_node (cs := [pool92,pool129,pool287]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead92, dead129, dead287])

def pool489 : List FTab := [63,4032,258048,266305,532610,1065220,16516608]

set_option maxHeartbeats 0 in
theorem dead489 : fits 6 pool489 = false :=
  replay_node (cs := [pool96,pool133]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead96, dead133])

def pool490 : List FTab := [63,4032,258048,266305,532610,1065220,16549384]

set_option maxHeartbeats 0 in
theorem dead490 : fits 6 pool490 = false :=
  replay_node (cs := [pool134]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead134])

def pool491 : List FTab := [63,4032,258048,266305,532610,1065220,16582160]

set_option maxHeartbeats 0 in
theorem dead491 : fits 6 pool491 = false :=
  replay_node (cs := [pool135]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead135])

def pool492 : List FTab := [63,4032,258048,266305,532610,1065220,16614936]

set_option maxHeartbeats 0 in
theorem dead492 : fits 6 pool492 = false :=
  replay_node (cs := [pool136]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead136])

def pool493 : List FTab := [63,4032,258048,266305,532610,1065220,16614975]

set_option maxHeartbeats 0 in
theorem dead493 : fits 6 pool493 = false :=
  replay_node (cs := [pool137,pool288,pool292,pool336]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead137, dead288, dead292, dead336])

def pool494 : List FTab := [63,4032,258048,266305,532610,1065279,16614936]

set_option maxHeartbeats 0 in
theorem dead494 : fits 6 pool494 = false :=
  replay_node (cs := [pool138,pool289,pool293,pool298]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead138, dead289, dead293, dead298])

def pool495 : List FTab := [63,4032,258048,266305,532610,1068996,16614936]

set_option maxHeartbeats 0 in
theorem dead495 : fits 6 pool495 = false :=
  replay_node (cs := [pool139]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead139])

def pool496 : List FTab := [63,4032,258048,266305,532610,1331525,16614936]

set_option maxHeartbeats 0 in
theorem dead496 : fits 6 pool496 = false :=
  replay_node (cs := [pool92,pool140]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead92, dead140])

def pool497 : List FTab := [63,4032,258048,266305,532610,2131464,16531716]

set_option maxHeartbeats 0 in
theorem dead497 : fits 6 pool497 = false :=
  replay_node (cs := [pool97]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead97])

def pool498 : List FTab := [63,4032,258048,266305,532610,4261392,16531716]

set_option maxHeartbeats 0 in
theorem dead498 : fits 6 pool498 = false :=
  replay_node (cs := [pool98]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead98])

def pool499 : List FTab := [63,4032,258048,266305,532610,6391320,16531456]

set_option maxHeartbeats 0 in
theorem dead499 : fits 6 pool499 = false :=
  replay_node (cs := [pool99,pool142]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead99, dead142])

def pool500 : List FTab := [63,4032,258048,266305,532610,6391320,16531775]

set_option maxHeartbeats 0 in
theorem dead500 : fits 6 pool500 = false :=
  replay_node (cs := [pool100,pool290,pool294,pool299]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead100, dead290, dead294, dead299])

def pool501 : List FTab := [63,4032,258048,266305,532610,6391359,16531716]

set_option maxHeartbeats 0 in
theorem dead501 : fits 6 pool501 = false :=
  replay_node (cs := [pool101,pool291,pool295,pool337]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead101, dead291, dead295, dead337])

def pool502 : List FTab := [63,4032,258048,266305,532610,6551064,16531716]

set_option maxHeartbeats 0 in
theorem dead502 : fits 6 pool502 = false :=
  replay_node (cs := [pool102]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead102])

def pool503 : List FTab := [63,4032,258048,266305,532610,6923930,16531716]

set_option maxHeartbeats 0 in
theorem dead503 : fits 6 pool503 = false :=
  replay_node (cs := [pool90,pool103]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead90, dead103])

def pool504 : List FTab := [63,4032,258048,266305,532610,16531716,16614936]

set_option maxHeartbeats 0 in
theorem dead504 : fits 6 pool504 = false :=
  replay_node (cs := [pool105,pool143]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead105, dead143])

def pool505 : List FTab := [63,4032,258048,266305,532671,1065220,16614936]

set_option maxHeartbeats 0 in
theorem dead505 : fits 6 pool505 = false :=
  replay_node (cs := [pool144,pool288,pool289,pool296,pool338]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead144, dead288, dead289, dead296, dead338])

def pool506 : List FTab := [63,4032,258048,266305,532671,6391320,16531716]

set_option maxHeartbeats 0 in
theorem dead506 : fits 6 pool506 = false :=
  replay_node (cs := [pool106,pool290,pool291,pool297,pool339]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead106, dead290, dead291, dead297, dead339])

def pool507 : List FTab := [63,4032,258048,266305,533122,1065220,16581648]

set_option maxHeartbeats 0 in
theorem dead507 : fits 6 pool507 = false :=
  replay_node (cs := [pool145]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead145])

def pool508 : List FTab := [63,4032,258048,266305,533122,4260880,16531716]

set_option maxHeartbeats 0 in
theorem dead508 : fits 6 pool508 = false :=
  replay_node (cs := [pool107]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead107])

def pool509 : List FTab := [63,4032,258048,266305,533634,1065220,16548360]

set_option maxHeartbeats 0 in
theorem dead509 : fits 6 pool509 = false :=
  replay_node (cs := [pool146]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead146])

def pool510 : List FTab := [63,4032,258048,266305,533634,2130440,16531716]

set_option maxHeartbeats 0 in
theorem dead510 : fits 6 pool510 = false :=
  replay_node (cs := [pool108]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead108])

def pool511 : List FTab := [63,4032,258048,266305,534146,1065220,16515072]

set_option maxHeartbeats 0 in
theorem dead511 : fits 6 pool511 = false :=
  replay_node (cs := [pool93,pool109,pool132,pool147]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead93, dead109, dead132, dead147])

def pool512 : List FTab := [63,4032,258048,266305,782466,6391320,16531716]

set_option maxHeartbeats 0 in
theorem dead512 : fits 6 pool512 = false :=
  replay_node (cs := [pool102]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead102])

def pool513 : List FTab := [63,4032,258048,266305,2663050,4793490,16531716]

set_option maxHeartbeats 0 in
theorem dead513 : fits 6 pool513 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool514 : List FTab := [63,4032,258048,266367,532610,1065220,16614936]

set_option maxHeartbeats 0 in
theorem dead514 : fits 6 pool514 = false :=
  replay_node (cs := [pool148,pool292,pool293,pool296,pool300]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead148, dead292, dead293, dead296, dead300])

def pool515 : List FTab := [63,4032,258048,266367,532610,6391320,16531716]

set_option maxHeartbeats 0 in
theorem dead515 : fits 6 pool515 = false :=
  replay_node (cs := [pool111,pool294,pool295,pool297,pool301]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead111, dead294, dead295, dead297, dead301])

def pool516 : List FTab := [63,4032,258048,270273,532610,1065220,16614936]

set_option maxHeartbeats 0 in
theorem dead516 : fits 6 pool516 = false :=
  replay_node (cs := [pool139]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead139])

def pool517 : List FTab := [63,4032,258048,282689,532610,2130440,16581648]

set_option maxHeartbeats 0 in
theorem dead517 : fits 6 pool517 = false :=
  replay_node (cs := [pool94,pool112,pool149]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead94, dead112, dead149])

def pool518 : List FTab := [63,4032,258048,282689,532610,4260880,16548360]

set_option maxHeartbeats 0 in
theorem dead518 : fits 6 pool518 = false :=
  replay_node (cs := [pool94,pool113,pool150]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead94, dead113, dead150])

def pool519 : List FTab := [63,4032,258048,282689,532610,6391320,16515072]

set_option maxHeartbeats 0 in
theorem dead519 : fits 6 pool519 = false :=
  replay_node (cs := [pool94,pool114,pool115,pool151]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead94, dead114, dead115, dead151])

def pool520 : List FTab := [63,4032,258111,266305,532610,1065220,16614936]

set_option maxHeartbeats 0 in
theorem dead520 : fits 6 pool520 = false :=
  replay_node (cs := [pool152,pool298,pool300,pool340]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead152, dead298, dead300, dead340])

def pool521 : List FTab := [63,4032,258111,266305,532610,6391320,16531716]

set_option maxHeartbeats 0 in
theorem dead521 : fits 6 pool521 = false :=
  replay_node (cs := [pool106,pool299,pool301,pool341]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead106, dead299, dead301, dead341])

def pool522 : List FTab := [63,4032,258560,266305,532610,1065220,16581648]

set_option maxHeartbeats 0 in
theorem dead522 : fits 6 pool522 = false :=
  replay_node (cs := [pool153]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead153])

def pool523 : List FTab := [63,4032,258560,266305,532610,4260880,16531716]

set_option maxHeartbeats 0 in
theorem dead523 : fits 6 pool523 = false :=
  replay_node (cs := [pool107]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead107])

def pool524 : List FTab := [63,4032,259072,266305,532610,1065220,16548360]

set_option maxHeartbeats 0 in
theorem dead524 : fits 6 pool524 = false :=
  replay_node (cs := [pool154]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead154])

def pool525 : List FTab := [63,4032,259072,266305,532610,2130440,16531716]

set_option maxHeartbeats 0 in
theorem dead525 : fits 6 pool525 = false :=
  replay_node (cs := [pool108]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead108])

def pool526 : List FTab := [63,4032,259584,266305,532610,1065220,16515072]

set_option maxHeartbeats 0 in
theorem dead526 : fits 6 pool526 = false :=
  replay_node (cs := [pool95,pool109,pool155,pool156]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead95, dead109, dead155, dead156])

def pool527 : List FTab := [63,4032,266305,532610,782466,1065220,16614936]

set_option maxHeartbeats 0 in
theorem dead527 : fits 6 pool527 = false :=
  replay_node (cs := [pool192]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead192])

def pool528 : List FTab := [63,4032,266305,532610,782466,6391320,16531716]

set_option maxHeartbeats 0 in
theorem dead528 : fits 6 pool528 = false :=
  replay_node (cs := [pool103]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead103])

def pool529 : List FTab := [63,4032,266305,532610,1065220,2355720,16516096]

set_option maxHeartbeats 0 in
theorem dead529 : fits 6 pool529 = false :=
  replay_node (cs := [pool193]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead193])

def pool530 : List FTab := [63,4032,266305,532610,1065220,2355720,16581695]

set_option maxHeartbeats 0 in
theorem dead530 : fits 6 pool530 = false :=
  replay_node (cs := [pool194,pool305,pool316,pool342]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead194, dead305, dead316, dead342])

def pool531 : List FTab := [63,4032,266305,532610,1065220,2355720,16614936]

set_option maxHeartbeats 0 in
theorem dead531 : fits 6 pool531 = false :=
  replay_node (cs := [pool195]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead195])

def pool532 : List FTab := [63,4032,266305,532610,1065220,2355775,16581648]

set_option maxHeartbeats 0 in
theorem dead532 : fits 6 pool532 = false :=
  replay_node (cs := [pool196,pool302,pool317,pool343]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead196, dead302, dead317, dead343])

def pool533 : List FTab := [63,4032,266305,532610,1065220,2356744,16515072]

set_option maxHeartbeats 0 in
theorem dead533 : fits 6 pool533 = false :=
  replay_node (cs := [pool158,pool197]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead158, dead197])

def pool534 : List FTab := [63,4032,266305,532610,1065220,2880138,16581648]

set_option maxHeartbeats 0 in
theorem dead534 : fits 6 pool534 = false :=
  replay_node (cs := [pool198]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead198])

def pool535 : List FTab := [63,4032,266305,532610,1065220,4453392,16515584]

set_option maxHeartbeats 0 in
theorem dead535 : fits 6 pool535 = false :=
  replay_node (cs := [pool199]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead199])

def pool536 : List FTab := [63,4032,266305,532610,1065220,4453392,16548415]

set_option maxHeartbeats 0 in
theorem dead536 : fits 6 pool536 = false :=
  replay_node (cs := [pool200,pool306,pool318,pool344]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead200, dead306, dead318, dead344])

def pool537 : List FTab := [63,4032,266305,532610,1065220,4453392,16614936]

set_option maxHeartbeats 0 in
theorem dead537 : fits 6 pool537 = false :=
  replay_node (cs := [pool201]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead201])

def pool538 : List FTab := [63,4032,266305,532610,1065220,4453439,16548360]

set_option maxHeartbeats 0 in
theorem dead538 : fits 6 pool538 = false :=
  replay_node (cs := [pool202,pool303,pool319,pool345]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead202, dead303, dead319, dead345])

def pool539 : List FTab := [63,4032,266305,532610,1065220,4453904,16515072]

set_option maxHeartbeats 0 in
theorem dead539 : fits 6 pool539 = false :=
  replay_node (cs := [pool159,pool203]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead159, dead203])

def pool540 : List FTab := [63,4032,266305,532610,1065220,4977810,16548360]

set_option maxHeartbeats 0 in
theorem dead540 : fits 6 pool540 = false :=
  replay_node (cs := [pool204]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead204])

def pool541 : List FTab := [63,4032,266305,532610,1065220,6551064,16515072]

set_option maxHeartbeats 0 in
theorem dead541 : fits 6 pool541 = false :=
  replay_node (cs := [pool160,pool205]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead160, dead205])

def pool542 : List FTab := [63,4032,266305,532610,1065220,6551064,16515135]

set_option maxHeartbeats 0 in
theorem dead542 : fits 6 pool542 = false :=
  replay_node (cs := [pool161,pool206,pool307,pool320,pool346]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead161, dead206, dead307, dead320, dead346])

def pool543 : List FTab := [63,4032,266305,532610,1065220,6551064,16531716]

set_option maxHeartbeats 0 in
theorem dead543 : fits 6 pool543 = false :=
  replay_node (cs := [pool162]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead162])

def pool544 : List FTab := [63,4032,266305,532610,1065220,6551064,16548360]

set_option maxHeartbeats 0 in
theorem dead544 : fits 6 pool544 = false :=
  replay_node (cs := [pool163,pool207]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead163, dead207])

def pool545 : List FTab := [63,4032,266305,532610,1065220,6551064,16581648]

set_option maxHeartbeats 0 in
theorem dead545 : fits 6 pool545 = false :=
  replay_node (cs := [pool164,pool208]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead164, dead208])

def pool546 : List FTab := [63,4032,266305,532610,1065220,6551064,16614936]

set_option maxHeartbeats 0 in
theorem dead546 : fits 6 pool546 = false :=
  replay_node (cs := [pool165,pool209]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead165, dead209])

def pool547 : List FTab := [63,4032,266305,532610,1065220,6551064,16648224]

set_option maxHeartbeats 0 in
theorem dead547 : fits 6 pool547 = false :=
  replay_node (cs := [pool166]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead166])

def pool548 : List FTab := [63,4032,266305,532610,1065220,6551103,16515072]

set_option maxHeartbeats 0 in
theorem dead548 : fits 6 pool548 = false :=
  replay_node (cs := [pool167,pool210,pool304,pool321,pool347]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead167, dead210, dead304, dead321, dead347])

def pool549 : List FTab := [63,4032,266305,532610,1065220,7075482,16515072]

set_option maxHeartbeats 0 in
theorem dead549 : fits 6 pool549 = false :=
  replay_node (cs := [pool168,pool211]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead168, dead211])

def pool550 : List FTab := [63,4032,266305,532610,1065220,8648736,16614936]

set_option maxHeartbeats 0 in
theorem dead550 : fits 6 pool550 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool551 : List FTab := [63,4032,266305,532610,1065279,2355720,16581648]

set_option maxHeartbeats 0 in
theorem dead551 : fits 6 pool551 = false :=
  replay_node (cs := [pool212,pool302,pool308,pool322]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead212, dead302, dead308, dead322])

def pool552 : List FTab := [63,4032,266305,532610,1065279,4453392,16548360]

set_option maxHeartbeats 0 in
theorem dead552 : fits 6 pool552 = false :=
  replay_node (cs := [pool213,pool303,pool309,pool323]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead213, dead303, dead309, dead323])

def pool553 : List FTab := [63,4032,266305,532610,1065279,6551064,16515072]

set_option maxHeartbeats 0 in
theorem dead553 : fits 6 pool553 = false :=
  replay_node (cs := [pool169,pool214,pool304,pool310,pool324]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead169, dead214, dead304, dead310, dead324])

def pool554 : List FTab := [63,4032,266305,532610,1068996,2355720,16581648]

set_option maxHeartbeats 0 in
theorem dead554 : fits 6 pool554 = false :=
  replay_node (cs := [pool215]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead215])

def pool555 : List FTab := [63,4032,266305,532610,1068996,4453392,16548360]

set_option maxHeartbeats 0 in
theorem dead555 : fits 6 pool555 = false :=
  replay_node (cs := [pool216]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead216])

def pool556 : List FTab := [63,4032,266305,532610,1068996,6551064,16515072]

set_option maxHeartbeats 0 in
theorem dead556 : fits 6 pool556 = false :=
  replay_node (cs := [pool217]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead217])

def pool557 : List FTab := [63,4032,266305,532610,1331525,2355720,16581648]

set_option maxHeartbeats 0 in
theorem dead557 : fits 6 pool557 = false :=
  replay_node (cs := [pool218]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead218])

def pool558 : List FTab := [63,4032,266305,532610,1331525,4453392,16548360]

set_option maxHeartbeats 0 in
theorem dead558 : fits 6 pool558 = false :=
  replay_node (cs := [pool219]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead219])

def pool559 : List FTab := [63,4032,266305,532610,1331525,6551064,16515072]

set_option maxHeartbeats 0 in
theorem dead559 : fits 6 pool559 = false :=
  replay_node (cs := [pool170,pool220]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead170, dead220])

def pool560 : List FTab := [63,4032,266305,532610,2355720,4453392,16531716]

set_option maxHeartbeats 0 in
theorem dead560 : fits 6 pool560 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool561 : List FTab := [63,4032,266305,532671,1065220,2355720,16581648]

set_option maxHeartbeats 0 in
theorem dead561 : fits 6 pool561 = false :=
  replay_node (cs := [pool224,pool305,pool308,pool325,pool348]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead224, dead305, dead308, dead325, dead348])

def pool562 : List FTab := [63,4032,266305,532671,1065220,4453392,16548360]

set_option maxHeartbeats 0 in
theorem dead562 : fits 6 pool562 = false :=
  replay_node (cs := [pool225,pool306,pool309,pool326,pool349]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead225, dead306, dead309, dead326, dead349])

def pool563 : List FTab := [63,4032,266305,532671,1065220,6551064,16515072]

set_option maxHeartbeats 0 in
theorem dead563 : fits 6 pool563 = false :=
  replay_node (cs := [pool171,pool226,pool307,pool310,pool327,pool350]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead171, dead226, dead307, dead310, dead327, dead350])

def pool564 : List FTab := [63,4032,266305,533122,1065220,4453392,16515072]

set_option maxHeartbeats 0 in
theorem dead564 : fits 6 pool564 = false :=
  replay_node (cs := [pool172,pool227]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead172, dead227])

def pool565 : List FTab := [63,4032,266305,533634,1065220,2355720,16515072]

set_option maxHeartbeats 0 in
theorem dead565 : fits 6 pool565 = false :=
  replay_node (cs := [pool173,pool228]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead173, dead228])

def pool566 : List FTab := [63,4032,266305,782466,1065220,2130440,16516096]

set_option maxHeartbeats 0 in
theorem dead566 : fits 6 pool566 = false :=
  replay_node (cs := [pool229]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead229])

def pool567 : List FTab := [63,4032,266305,782466,1065220,2131464,16515072]

set_option maxHeartbeats 0 in
theorem dead567 : fits 6 pool567 = false :=
  replay_node (cs := [pool97,pool174,pool230]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead97, dead174, dead230])

def pool568 : List FTab := [63,4032,266305,782466,1065220,2663050,16581648]

set_option maxHeartbeats 0 in
theorem dead568 : fits 6 pool568 = false :=
  replay_node (cs := [pool231]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead231])

def pool569 : List FTab := [63,4032,266305,782466,1065220,4260880,16515584]

set_option maxHeartbeats 0 in
theorem dead569 : fits 6 pool569 = false :=
  replay_node (cs := [pool232]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead232])

def pool570 : List FTab := [63,4032,266305,782466,1065220,4261392,16515072]

set_option maxHeartbeats 0 in
theorem dead570 : fits 6 pool570 = false :=
  replay_node (cs := [pool98,pool175,pool233]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead98, dead175, dead233])

def pool571 : List FTab := [63,4032,266305,782466,1065220,4793490,16548360]

set_option maxHeartbeats 0 in
theorem dead571 : fits 6 pool571 = false :=
  replay_node (cs := [pool234]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead234])

def pool572 : List FTab := [63,4032,266305,782466,1065220,6391320,16515135]

set_option maxHeartbeats 0 in
theorem dead572 : fits 6 pool572 = false :=
  replay_node (cs := [pool100,pool176,pool235,pool313,pool328,pool351]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead100, dead176, dead235, dead313, dead328, dead351])

def pool573 : List FTab := [63,4032,266305,782466,1065220,6391320,16531716]

set_option maxHeartbeats 0 in
theorem dead573 : fits 6 pool573 = false :=
  replay_node (cs := [pool177]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead177])

def pool574 : List FTab := [63,4032,266305,782466,1065220,6391359,16515072]

set_option maxHeartbeats 0 in
theorem dead574 : fits 6 pool574 = false :=
  replay_node (cs := [pool101,pool178,pool236,pool311,pool329,pool352]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead101, dead178, dead236, dead311, dead329, dead352])

def pool575 : List FTab := [63,4032,266305,782466,1065220,6551064,16515072]

set_option maxHeartbeats 0 in
theorem dead575 : fits 6 pool575 = false :=
  replay_node (cs := [pool102,pool179,pool237]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead102, dead179, dead237])

def pool576 : List FTab := [63,4032,266305,782466,1065220,6923930,16515072]

set_option maxHeartbeats 0 in
theorem dead576 : fits 6 pool576 = false :=
  replay_node (cs := [pool91,pool103,pool180,pool238]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead91, dead103, dead180, dead238])

def pool577 : List FTab := [63,4032,266305,782466,1065220,7075482,16515072]

set_option maxHeartbeats 0 in
theorem dead577 : fits 6 pool577 = false :=
  replay_node (cs := [pool91,pool104,pool181,pool239]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead91, dead104, dead181, dead239])

def pool578 : List FTab := [63,4032,266305,782466,1065220,16515072,16614936]

set_option maxHeartbeats 0 in
theorem dead578 : fits 6 pool578 = false :=
  replay_node (cs := [pool105,pool240]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead105, dead240])

def pool579 : List FTab := [63,4032,266305,782466,1065220,16548360,16581648]

set_option maxHeartbeats 0 in
theorem dead579 : fits 6 pool579 = false :=
  replay_node (cs := [pool241]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead241])

def pool580 : List FTab := [63,4032,266305,782466,1065279,6391320,16515072]

set_option maxHeartbeats 0 in
theorem dead580 : fits 6 pool580 = false :=
  replay_node (cs := [pool100,pool182,pool242,pool311,pool314,pool330]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead100, dead182, dead242, dead311, dead314, dead330])

def pool581 : List FTab := [63,4032,266305,782466,1068996,6391320,16515072]

set_option maxHeartbeats 0 in
theorem dead581 : fits 6 pool581 = false :=
  replay_node (cs := [pool88,pool243]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead88, dead243])

def pool582 : List FTab := [63,4032,266305,782466,1331525,6391320,16515072]

set_option maxHeartbeats 0 in
theorem dead582 : fits 6 pool582 = false :=
  replay_node (cs := [pool183,pool244]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead183, dead244])

def pool583 : List FTab := [63,4032,266305,782466,2130440,4260880,16531456]

set_option maxHeartbeats 0 in
theorem dead583 : fits 6 pool583 = false :=
  replay_node (cs := [pool99,pool246]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead99, dead246])

def pool584 : List FTab := [63,4032,266305,782466,2130440,4260880,16531775]

set_option maxHeartbeats 0 in
theorem dead584 : fits 6 pool584 = false :=
  replay_node (cs := [pool100,pool315,pool331]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead100, dead315, dead331])

def pool585 : List FTab := [63,4032,266305,782466,2130440,4260927,16531716]

set_option maxHeartbeats 0 in
theorem dead585 : fits 6 pool585 = false :=
  replay_node (cs := [pool101,pool312,pool332,pool353]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead101, dead312, dead332, dead353])

def pool586 : List FTab := [63,4032,266305,782466,2130440,4453392,16531716]

set_option maxHeartbeats 0 in
theorem dead586 : fits 6 pool586 = false :=
  replay_node (cs := [pool102]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead102])

def pool587 : List FTab := [63,4032,266305,782466,2130440,4793490,16531716]

set_option maxHeartbeats 0 in
theorem dead587 : fits 6 pool587 = false :=
  replay_node (cs := [pool103]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead103])

def pool588 : List FTab := [63,4032,266305,782466,2130440,4977810,16531716]

set_option maxHeartbeats 0 in
theorem dead588 : fits 6 pool588 = false :=
  replay_node (cs := [pool104,pool110]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead104, dead110])

def pool589 : List FTab := [63,4032,266305,782466,2130440,6391320,16531716]

set_option maxHeartbeats 0 in
theorem dead589 : fits 6 pool589 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool590 : List FTab := [63,4032,266305,782466,2130440,16531716,16581648]

set_option maxHeartbeats 0 in
theorem dead590 : fits 6 pool590 = false :=
  replay_node (cs := [pool105,pool247]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead105, dead247])

def pool591 : List FTab := [63,4032,266305,782466,2130495,4260880,16531716]

set_option maxHeartbeats 0 in
theorem dead591 : fits 6 pool591 = false :=
  replay_node (cs := [pool101,pool312,pool333,pool354]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead101, dead312, dead333, dead354])

def pool592 : List FTab := [63,4032,266305,782466,2355720,4260880,16531716]

set_option maxHeartbeats 0 in
theorem dead592 : fits 6 pool592 = false :=
  replay_node (cs := [pool102]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead102])

def pool593 : List FTab := [63,4032,266305,782466,2663050,4260880,16531716]

set_option maxHeartbeats 0 in
theorem dead593 : fits 6 pool593 = false :=
  replay_node (cs := [pool103]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead103])

def pool594 : List FTab := [63,4032,266305,782466,2880138,4260880,16531716]

set_option maxHeartbeats 0 in
theorem dead594 : fits 6 pool594 = false :=
  replay_node (cs := [pool104,pool110]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead104, dead110])

def pool595 : List FTab := [63,4032,266305,782466,4260880,6391320,16531716]

set_option maxHeartbeats 0 in
theorem dead595 : fits 6 pool595 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool596 : List FTab := [63,4032,266305,782466,4260880,16531716,16548360]

set_option maxHeartbeats 0 in
theorem dead596 : fits 6 pool596 = false :=
  replay_node (cs := [pool105,pool248]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead105, dead248])

def pool597 : List FTab := [63,4032,266305,782466,6391320,8521760,16531716]

set_option maxHeartbeats 0 in
theorem dead597 : fits 6 pool597 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool598 : List FTab := [63,4032,266305,782466,6391320,16515072,16531716]

set_option maxHeartbeats 0 in
theorem dead598 : fits 6 pool598 = false :=
  replay_node (cs := [pool105,pool249]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead105, dead249])

def pool599 : List FTab := [63,4032,266305,782466,6391320,16531716]

set_option maxHeartbeats 0 in
theorem dead599 : fits 6 pool599 = false :=
  replay_node (cs := [pool87,pool100,pool101,pool104,pool106,pool111,pool116,pool157]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead87, dead100, dead101, dead104, dead106, dead111, dead116, dead157])

def pool600 : List FTab := [63,4032,266305,782466,6391320,16531716,16777215]

set_option maxHeartbeats 0 in
theorem dead600 : fits 6 pool600 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool601 : List FTab := [63,4032,266305,782527,1065220,6391320,16515072]

set_option maxHeartbeats 0 in
theorem dead601 : fits 6 pool601 = false :=
  replay_node (cs := [pool106,pool184,pool250,pool313,pool314,pool334,pool355]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead106, dead184, dead250, dead313, dead314, dead334, dead355])

def pool602 : List FTab := [63,4032,266305,782527,2130440,4260880,16531716]

set_option maxHeartbeats 0 in
theorem dead602 : fits 6 pool602 = false :=
  replay_node (cs := [pool106,pool315,pool335,pool356]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead106, dead315, dead335, dead356])

def pool603 : List FTab := [63,4032,266305,782978,1065220,4260880,16515072]

set_option maxHeartbeats 0 in
theorem dead603 : fits 6 pool603 = false :=
  replay_node (cs := [pool107,pool185,pool251]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead107, dead185, dead251])

def pool604 : List FTab := [63,4032,266305,783490,1065220,2130440,16515072]

set_option maxHeartbeats 0 in
theorem dead604 : fits 6 pool604 = false :=
  replay_node (cs := [pool108,pool186,pool252]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead108, dead186, dead252])

def pool605 : List FTab := [63,4032,266305,1065220,2663050,4977810,16515072]

set_option maxHeartbeats 0 in
theorem dead605 : fits 6 pool605 = false :=
  replay_node (cs := [pool187,pool253]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead187, dead253])

def pool606 : List FTab := [63,4032,266305,1065220,2880138,4793490,16515072]

set_option maxHeartbeats 0 in
theorem dead606 : fits 6 pool606 = false :=
  replay_node (cs := [pool188,pool254]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead188, dead254])

def pool607 : List FTab := [63,4032,266305,1065220,2880138,4977810,16515072]

set_option maxHeartbeats 0 in
theorem dead607 : fits 6 pool607 = false :=
  replay_node (cs := [pool110,pool189,pool255]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead110, dead189, dead255])

def pool608 : List FTab := [63,4032,266367,532610,1065220,2355720,16581648]

set_option maxHeartbeats 0 in
theorem dead608 : fits 6 pool608 = false :=
  replay_node (cs := [pool256,pool316,pool317,pool322,pool325]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead256, dead316, dead317, dead322, dead325])

def pool609 : List FTab := [63,4032,266367,532610,1065220,4453392,16548360]

set_option maxHeartbeats 0 in
theorem dead609 : fits 6 pool609 = false :=
  replay_node (cs := [pool257,pool318,pool319,pool323,pool326]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead257, dead318, dead319, dead323, dead326])

def pool610 : List FTab := [63,4032,266367,532610,1065220,6551064,16515072]

set_option maxHeartbeats 0 in
theorem dead610 : fits 6 pool610 = false :=
  replay_node (cs := [pool190,pool258,pool320,pool321,pool324,pool327]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead190, dead258, dead320, dead321, dead324, dead327])

def pool611 : List FTab := [63,4032,266367,782466,1065220,6391320,16515072]

set_option maxHeartbeats 0 in
theorem dead611 : fits 6 pool611 = false :=
  replay_node (cs := [pool111,pool191,pool259,pool328,pool329,pool330,pool334]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead111, dead191, dead259, dead328, dead329, dead330, dead334])

def pool612 : List FTab := [63,4032,266367,782466,2130440,4260880,16531716]

set_option maxHeartbeats 0 in
theorem dead612 : fits 6 pool612 = false :=
  replay_node (cs := [pool111,pool331,pool332,pool333,pool335]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead111, dead331, dead332, dead333, dead335])

def pool613 : List FTab := [63,4032,270273,532610,1065220,2355720,16581648]

set_option maxHeartbeats 0 in
theorem dead613 : fits 6 pool613 = false :=
  replay_node (cs := [pool215]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead215])

def pool614 : List FTab := [63,4032,270273,532610,1065220,4453392,16548360]

set_option maxHeartbeats 0 in
theorem dead614 : fits 6 pool614 = false :=
  replay_node (cs := [pool216]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead216])

def pool615 : List FTab := [63,4032,270273,532610,1065220,6551064,16515072]

set_option maxHeartbeats 0 in
theorem dead615 : fits 6 pool615 = false :=
  replay_node (cs := [pool217]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead217])

def pool616 : List FTab := [63,4032,270273,782466,1065220,6391320,16515072]

set_option maxHeartbeats 0 in
theorem dead616 : fits 6 pool616 = false :=
  replay_node (cs := [pool89,pool243]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead89, dead243])

def pool617 : List FTab := [63,4032,282689,532610,2130440,4453392,16515072]

set_option maxHeartbeats 0 in
theorem dead617 : fits 6 pool617 = false :=
  replay_node (cs := [pool113,pool114,pool260]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead113, dead114, dead260])

def pool618 : List FTab := [63,4032,282689,532610,2355720,4260880,16515072]

set_option maxHeartbeats 0 in
theorem dead618 : fits 6 pool618 = false :=
  replay_node (cs := [pool112,pool114,pool261]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead112, dead114, dead261])

def pool619 : List FTab := [63,4032,282689,782466,2130440,4260880,16515072]

set_option maxHeartbeats 0 in
theorem dead619 : fits 6 pool619 = false :=
  replay_node (cs := [pool115,pool262]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead115, dead262])

def pool620 : List FTab := [63,4095,258048,266305,532610,1065220,16614936]

set_option maxHeartbeats 0 in
theorem dead620 : fits 6 pool620 = false :=
  replay_node (cs := [pool148,pool336,pool338,pool340]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead148, dead336, dead338, dead340])

def pool621 : List FTab := [63,4095,258048,266305,532610,6391320,16531716]

set_option maxHeartbeats 0 in
theorem dead621 : fits 6 pool621 = false :=
  replay_node (cs := [pool116,pool337,pool339,pool341]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead116, dead337, dead339, dead341])

def pool622 : List FTab := [63,4095,266305,532610,1065220,2355720,16581648]

set_option maxHeartbeats 0 in
theorem dead622 : fits 6 pool622 = false :=
  replay_node (cs := [pool256,pool342,pool343,pool348]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead256, dead342, dead343, dead348])

def pool623 : List FTab := [63,4095,266305,532610,1065220,4453392,16548360]

set_option maxHeartbeats 0 in
theorem dead623 : fits 6 pool623 = false :=
  replay_node (cs := [pool257,pool344,pool345,pool349]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead257, dead344, dead345, dead349])

def pool624 : List FTab := [63,4095,266305,532610,1065220,6551064,16515072]

set_option maxHeartbeats 0 in
theorem dead624 : fits 6 pool624 = false :=
  replay_node (cs := [pool169,pool258,pool346,pool347,pool350]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead169, dead258, dead346, dead347, dead350])

def pool625 : List FTab := [63,4095,266305,782466,1065220,6391320,16515072]

set_option maxHeartbeats 0 in
theorem dead625 : fits 6 pool625 = false :=
  replay_node (cs := [pool116,pool182,pool259,pool351,pool352,pool355]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead116, dead182, dead259, dead351, dead352, dead355])

def pool626 : List FTab := [63,4095,266305,782466,2130440,4260880,16531716]

set_option maxHeartbeats 0 in
theorem dead626 : fits 6 pool626 = false :=
  replay_node (cs := [pool116,pool353,pool354,pool356]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead116, dead353, dead354, dead356])

def pool627 : List FTab := [63,16384,258048,270273,532610,2130440,16581648]

set_option maxHeartbeats 0 in
theorem dead627 : fits 6 pool627 = false :=
  replay_node (cs := [pool117,pool118,pool149,pool357]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead117, dead118, dead149, dead357])

def pool628 : List FTab := [63,16384,258048,270273,532610,4260880,16548360]

set_option maxHeartbeats 0 in
theorem dead628 : fits 6 pool628 = false :=
  replay_node (cs := [pool117,pool119,pool150,pool358]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead117, dead119, dead150, dead358])

def pool629 : List FTab := [63,16384,258048,270273,532610,6391320,16515072]

set_option maxHeartbeats 0 in
theorem dead629 : fits 6 pool629 = false :=
  replay_node (cs := [pool117,pool120,pool121,pool142,pool151,pool359]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead117, dead120, dead121, dead142, dead151, dead359])

def pool630 : List FTab := [63,16384,270273,532610,2130440,4453392,16515072]

set_option maxHeartbeats 0 in
theorem dead630 : fits 6 pool630 = false :=
  replay_node (cs := [pool119,pool120,pool260,pool360]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead119, dead120, dead260, dead360])

def pool631 : List FTab := [63,16384,270273,532610,2355720,4260880,16515072]

set_option maxHeartbeats 0 in
theorem dead631 : fits 6 pool631 = false :=
  replay_node (cs := [pool118,pool120,pool261,pool361]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead118, dead120, dead261, dead361])

def pool632 : List FTab := [63,16384,270273,782466,2130440,4260880,16515072]

set_option maxHeartbeats 0 in
theorem dead632 : fits 6 pool632 = false :=
  replay_node (cs := [pool121,pool246,pool262,pool362]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead121, dead246, dead262, dead362])

def pool633 : List FTab := [63,20416,258048,266305,532610,2130440,16581648]

set_option maxHeartbeats 0 in
theorem dead633 : fits 6 pool633 = false :=
  replay_node (cs := [pool122,pool123,pool149]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead122, dead123, dead149])

def pool634 : List FTab := [63,20416,258048,266305,532610,4260880,16548360]

set_option maxHeartbeats 0 in
theorem dead634 : fits 6 pool634 = false :=
  replay_node (cs := [pool122,pool124,pool150]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead122, dead124, dead150])

def pool635 : List FTab := [63,20416,258048,266305,532610,6391320,16515072]

set_option maxHeartbeats 0 in
theorem dead635 : fits 6 pool635 = false :=
  replay_node (cs := [pool122,pool125,pool126,pool151]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead122, dead125, dead126, dead151])

def pool636 : List FTab := [63,20416,266305,532610,2130440,4453392,16515072]

set_option maxHeartbeats 0 in
theorem dead636 : fits 6 pool636 = false :=
  replay_node (cs := [pool124,pool125,pool260]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead124, dead125, dead260])

def pool637 : List FTab := [63,20416,266305,532610,2355720,4260880,16515072]

set_option maxHeartbeats 0 in
theorem dead637 : fits 6 pool637 = false :=
  replay_node (cs := [pool123,pool125,pool261]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead123, dead125, dead261])

def pool638 : List FTab := [63,20416,266305,782466,2130440,4260880,16515072]

set_option maxHeartbeats 0 in
theorem dead638 : fits 6 pool638 = false :=
  replay_node (cs := [pool126,pool262]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead126, dead262])

def pool639 : List FTab := [63,20480,270273,532610,2130440,4260880,16515072]

set_option maxHeartbeats 0 in
theorem dead639 : fits 6 pool639 = false :=
  replay_node (cs := [pool127,pool128,pool129,pool363]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead127, dead128, dead129, dead363])

def pool640 : List FTab := [63,258048,266305,270273,532610,1065220,16614936]

set_option maxHeartbeats 0 in
theorem dead640 : fits 6 pool640 = false :=
  replay_node (cs := [pool140]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead140])

def pool641 : List FTab := [63,258048,266305,270273,532610,6391320,16531716]

set_option maxHeartbeats 0 in
theorem dead641 : fits 6 pool641 = false :=
  replay_node (cs := [pool157]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead157])

def pool642 : List FTab := [63,258048,266305,532610,1068996,2131464,16515072]

set_option maxHeartbeats 0 in
theorem dead642 : fits 6 pool642 = false :=
  replay_node (cs := [pool158,pool174]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead158, dead174])

def pool643 : List FTab := [63,258048,266305,532610,1068996,4261392,16515072]

set_option maxHeartbeats 0 in
theorem dead643 : fits 6 pool643 = false :=
  replay_node (cs := [pool159,pool175]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead159, dead175])

def pool644 : List FTab := [63,258048,266305,532610,1068996,6391320,16515135]

set_option maxHeartbeats 0 in
theorem dead644 : fits 6 pool644 = false :=
  replay_node (cs := [pool161,pool176,pool365,pool368,pool392]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead161, dead176, dead365, dead368, dead392])

def pool645 : List FTab := [63,258048,266305,532610,1068996,6391320,16531716]

set_option maxHeartbeats 0 in
theorem dead645 : fits 6 pool645 = false :=
  replay_node (cs := [pool162,pool177]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead162, dead177])

def pool646 : List FTab := [63,258048,266305,532610,1068996,6391320,16548360]

set_option maxHeartbeats 0 in
theorem dead646 : fits 6 pool646 = false :=
  replay_node (cs := [pool163]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead163])

def pool647 : List FTab := [63,258048,266305,532610,1068996,6391320,16581648]

set_option maxHeartbeats 0 in
theorem dead647 : fits 6 pool647 = false :=
  replay_node (cs := [pool164]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead164])

def pool648 : List FTab := [63,258048,266305,532610,1068996,6391320,16614936]

set_option maxHeartbeats 0 in
theorem dead648 : fits 6 pool648 = false :=
  replay_node (cs := [pool165]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead165])

def pool649 : List FTab := [63,258048,266305,532610,1068996,6391320,16648224]

set_option maxHeartbeats 0 in
theorem dead649 : fits 6 pool649 = false :=
  replay_node (cs := [pool166]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead166])

def pool650 : List FTab := [63,258048,266305,532610,1068996,6391359,16515072]

set_option maxHeartbeats 0 in
theorem dead650 : fits 6 pool650 = false :=
  replay_node (cs := [pool167,pool178,pool364,pool366,pool369]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead167, dead178, dead364, dead366, dead369])

def pool651 : List FTab := [63,258048,266305,532610,1068996,6551064,16515072]

set_option maxHeartbeats 0 in
theorem dead651 : fits 6 pool651 = false :=
  replay_node (cs := [pool179]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead179])

def pool652 : List FTab := [63,258048,266305,532610,1068996,6923930,16515072]

set_option maxHeartbeats 0 in
theorem dead652 : fits 6 pool652 = false :=
  replay_node (cs := [pool168,pool180]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead168, dead180])

def pool653 : List FTab := [63,258048,266305,532610,1069055,6391320,16515072]

set_option maxHeartbeats 0 in
theorem dead653 : fits 6 pool653 = false :=
  replay_node (cs := [pool169,pool182,pool364,pool367,pool393]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead169, dead182, dead364, dead367, dead393])

def pool654 : List FTab := [63,258048,266305,532610,1335237,6391320,16515072]

set_option maxHeartbeats 0 in
theorem dead654 : fits 6 pool654 = false :=
  replay_node (cs := [pool170,pool183]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead170, dead183])

def pool655 : List FTab := [63,258048,266305,532610,6391320,8523744,16531716]

set_option maxHeartbeats 0 in
theorem dead655 : fits 6 pool655 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool656 : List FTab := [63,258048,266305,532671,1068996,6391320,16515072]

set_option maxHeartbeats 0 in
theorem dead656 : fits 6 pool656 = false :=
  replay_node (cs := [pool171,pool184,pool365,pool366,pool367,pool370]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead171, dead184, dead365, dead366, dead367, dead370])

def pool657 : List FTab := [63,258048,266305,533122,1068996,4260880,16515072]

set_option maxHeartbeats 0 in
theorem dead657 : fits 6 pool657 = false :=
  replay_node (cs := [pool172,pool185]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead172, dead185])

def pool658 : List FTab := [63,258048,266305,533634,1068996,2130440,16515072]

set_option maxHeartbeats 0 in
theorem dead658 : fits 6 pool658 = false :=
  replay_node (cs := [pool173,pool186]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead173, dead186])

def pool659 : List FTab := [63,258048,266305,782466,1068996,6391320,16515072]

set_option maxHeartbeats 0 in
theorem dead659 : fits 6 pool659 = false :=
  replay_node (cs := [pool179]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead179])

def pool660 : List FTab := [63,258048,266305,1068996,2663050,4793490,16515072]

set_option maxHeartbeats 0 in
theorem dead660 : fits 6 pool660 = false :=
  replay_node (cs := [pool187,pool188]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead187, dead188])

def pool661 : List FTab := [63,258048,266367,532610,1068996,6391320,16515072]

set_option maxHeartbeats 0 in
theorem dead661 : fits 6 pool661 = false :=
  replay_node (cs := [pool190,pool191,pool368,pool369,pool370,pool394]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead190, dead191, dead368, dead369, dead370, dead394])

def pool662 : List FTab := [63,258048,270273,532610,1065220,2130440,16516096]

set_option maxHeartbeats 0 in
theorem dead662 : fits 6 pool662 = false :=
  replay_node (cs := [pool134,pool193,pool229]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead134, dead193, dead229])

def pool663 : List FTab := [63,258048,270273,532610,1065220,2130440,16581695]

set_option maxHeartbeats 0 in
theorem dead663 : fits 6 pool663 = false :=
  replay_node (cs := [pool137,pool194,pool374,pool383]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead137, dead194, dead374, dead383])

def pool664 : List FTab := [63,258048,270273,532610,1065220,2130440,16614936]

set_option maxHeartbeats 0 in
theorem dead664 : fits 6 pool664 = false :=
  replay_node (cs := [pool195]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead195])

def pool665 : List FTab := [63,258048,270273,532610,1065220,2130495,16581648]

set_option maxHeartbeats 0 in
theorem dead665 : fits 6 pool665 = false :=
  replay_node (cs := [pool137,pool196,pool371,pool375,pool384]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead137, dead196, dead371, dead375, dead384])

def pool666 : List FTab := [63,258048,270273,532610,1065220,2131464,16515072]

set_option maxHeartbeats 0 in
theorem dead666 : fits 6 pool666 = false :=
  replay_node (cs := [pool134,pool197,pool230]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead134, dead197, dead230])

def pool667 : List FTab := [63,258048,270273,532610,1065220,2355720,16581648]

set_option maxHeartbeats 0 in
theorem dead667 : fits 6 pool667 = false :=
  replay_node (cs := [pool118]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead118])

def pool668 : List FTab := [63,258048,270273,532610,1065220,2663050,16581648]

set_option maxHeartbeats 0 in
theorem dead668 : fits 6 pool668 = false :=
  replay_node (cs := [pool198,pool231]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead198, dead231])

def pool669 : List FTab := [63,258048,270273,532610,1065220,4260880,16515584]

set_option maxHeartbeats 0 in
theorem dead669 : fits 6 pool669 = false :=
  replay_node (cs := [pool135,pool199,pool232]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead135, dead199, dead232])

def pool670 : List FTab := [63,258048,270273,532610,1065220,4260880,16548415]

set_option maxHeartbeats 0 in
theorem dead670 : fits 6 pool670 = false :=
  replay_node (cs := [pool137,pool200,pool376,pool385]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead137, dead200, dead376, dead385])

def pool671 : List FTab := [63,258048,270273,532610,1065220,4260880,16614936]

set_option maxHeartbeats 0 in
theorem dead671 : fits 6 pool671 = false :=
  replay_node (cs := [pool201]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead201])

def pool672 : List FTab := [63,258048,270273,532610,1065220,4260927,16548360]

set_option maxHeartbeats 0 in
theorem dead672 : fits 6 pool672 = false :=
  replay_node (cs := [pool137,pool202,pool372,pool377,pool386]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead137, dead202, dead372, dead377, dead386])

def pool673 : List FTab := [63,258048,270273,532610,1065220,4261392,16515072]

set_option maxHeartbeats 0 in
theorem dead673 : fits 6 pool673 = false :=
  replay_node (cs := [pool135,pool203,pool233]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead135, dead203, dead233])

def pool674 : List FTab := [63,258048,270273,532610,1065220,4453392,16548360]

set_option maxHeartbeats 0 in
theorem dead674 : fits 6 pool674 = false :=
  replay_node (cs := [pool119]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead119])

def pool675 : List FTab := [63,258048,270273,532610,1065220,4793490,16548360]

set_option maxHeartbeats 0 in
theorem dead675 : fits 6 pool675 = false :=
  replay_node (cs := [pool204,pool234]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead204, dead234])

def pool676 : List FTab := [63,258048,270273,532610,1065220,6391320,16515135]

set_option maxHeartbeats 0 in
theorem dead676 : fits 6 pool676 = false :=
  replay_node (cs := [pool137,pool206,pool235,pool378,pool387,pool395]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead137, dead206, dead235, dead378, dead387, dead395])

def pool677 : List FTab := [63,258048,270273,532610,1065220,6391320,16548360]

set_option maxHeartbeats 0 in
theorem dead677 : fits 6 pool677 = false :=
  replay_node (cs := [pool136,pool207]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead136, dead207])

def pool678 : List FTab := [63,258048,270273,532610,1065220,6391320,16581648]

set_option maxHeartbeats 0 in
theorem dead678 : fits 6 pool678 = false :=
  replay_node (cs := [pool136,pool208]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead136, dead208])

def pool679 : List FTab := [63,258048,270273,532610,1065220,6391320,16614936]

set_option maxHeartbeats 0 in
theorem dead679 : fits 6 pool679 = false :=
  replay_node (cs := [pool209]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead209])

def pool680 : List FTab := [63,258048,270273,532610,1065220,6391359,16515072]

set_option maxHeartbeats 0 in
theorem dead680 : fits 6 pool680 = false :=
  replay_node (cs := [pool137,pool210,pool236,pool373,pool379,pool388]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead137, dead210, dead236, dead373, dead379, dead388])

def pool681 : List FTab := [63,258048,270273,532610,1065220,6551064,16515072]

set_option maxHeartbeats 0 in
theorem dead681 : fits 6 pool681 = false :=
  replay_node (cs := [pool120,pool237]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead120, dead237])

def pool682 : List FTab := [63,258048,270273,532610,1065220,6923930,16515072]

set_option maxHeartbeats 0 in
theorem dead682 : fits 6 pool682 = false :=
  replay_node (cs := [pool211,pool238]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead211, dead238])

def pool683 : List FTab := [63,258048,270273,532610,1065220,8521760,16614936]

set_option maxHeartbeats 0 in
theorem dead683 : fits 6 pool683 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool684 : List FTab := [63,258048,270273,532610,1065220,16515072,16614936]

set_option maxHeartbeats 0 in
theorem dead684 : fits 6 pool684 = false :=
  replay_node (cs := [pool143,pool240]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead143, dead240])

def pool685 : List FTab := [63,258048,270273,532610,1065220,16548360,16581648]

set_option maxHeartbeats 0 in
theorem dead685 : fits 6 pool685 = false :=
  replay_node (cs := [pool136,pool241]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead136, dead241])

def pool686 : List FTab := [63,258048,270273,532610,1065220,16548360,16614936]

set_option maxHeartbeats 0 in
theorem dead686 : fits 6 pool686 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool687 : List FTab := [63,258048,270273,532610,1065220,16581648,16614936]

set_option maxHeartbeats 0 in
theorem dead687 : fits 6 pool687 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool688 : List FTab := [63,258048,270273,532610,1065220,16614936]

set_option maxHeartbeats 0 in
theorem dead688 : fits 6 pool688 = false :=
  replay_node (cs := [pool117,pool137,pool138,pool141,pool144,pool148,pool152,pool192]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead117, dead137, dead138, dead141, dead144, dead148, dead152, dead192])

def pool689 : List FTab := [63,258048,270273,532610,1065220,16614936,16777215]

set_option maxHeartbeats 0 in
theorem dead689 : fits 6 pool689 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool690 : List FTab := [63,258048,270273,532610,1065279,2130440,16581648]

set_option maxHeartbeats 0 in
theorem dead690 : fits 6 pool690 = false :=
  replay_node (cs := [pool138,pool212,pool371,pool380,pool396]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead138, dead212, dead371, dead380, dead396])

def pool691 : List FTab := [63,258048,270273,532610,1065279,4260880,16548360]

set_option maxHeartbeats 0 in
theorem dead691 : fits 6 pool691 = false :=
  replay_node (cs := [pool138,pool213,pool372,pool381,pool397]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead138, dead213, dead372, dead381, dead397])

def pool692 : List FTab := [63,258048,270273,532610,1065279,6391320,16515072]

set_option maxHeartbeats 0 in
theorem dead692 : fits 6 pool692 = false :=
  replay_node (cs := [pool138,pool214,pool242,pool373,pool382,pool398]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead138, dead214, dead242, dead373, dead382, dead398])

def pool693 : List FTab := [63,258048,270273,532610,1068996,2130440,16581648]

set_option maxHeartbeats 0 in
theorem dead693 : fits 6 pool693 = false :=
  replay_node (cs := [pool139,pool215]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead139, dead215])

def pool694 : List FTab := [63,258048,270273,532610,1068996,4260880,16548360]

set_option maxHeartbeats 0 in
theorem dead694 : fits 6 pool694 = false :=
  replay_node (cs := [pool139,pool216]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead139, dead216])

def pool695 : List FTab := [63,258048,270273,532610,1068996,6391320,16515072]

set_option maxHeartbeats 0 in
theorem dead695 : fits 6 pool695 = false :=
  replay_node (cs := [pool139,pool217,pool243]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead139, dead217, dead243])

def pool696 : List FTab := [63,258048,270273,532610,1331525,2130440,16581648]

set_option maxHeartbeats 0 in
theorem dead696 : fits 6 pool696 = false :=
  replay_node (cs := [pool127,pool140,pool218]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead127, dead140, dead218])

def pool697 : List FTab := [63,258048,270273,532610,1331525,4260880,16548360]

set_option maxHeartbeats 0 in
theorem dead697 : fits 6 pool697 = false :=
  replay_node (cs := [pool128,pool140,pool219]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead128, dead140, dead219])

def pool698 : List FTab := [63,258048,270273,532610,1331525,6391320,16515072]

set_option maxHeartbeats 0 in
theorem dead698 : fits 6 pool698 = false :=
  replay_node (cs := [pool129,pool140,pool220,pool244]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead129, dead140, dead220, dead244])

def pool699 : List FTab := [63,258048,270273,532610,1335237,2130440,16581648]

set_option maxHeartbeats 0 in
theorem dead699 : fits 6 pool699 = false :=
  replay_node (cs := [pool127,pool141,pool221]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead127, dead141, dead221])

def pool700 : List FTab := [63,258048,270273,532610,1335237,4260880,16548360]

set_option maxHeartbeats 0 in
theorem dead700 : fits 6 pool700 = false :=
  replay_node (cs := [pool128,pool141,pool222]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead128, dead141, dead222])

def pool701 : List FTab := [63,258048,270273,532610,1335237,6391320,16515072]

set_option maxHeartbeats 0 in
theorem dead701 : fits 6 pool701 = false :=
  replay_node (cs := [pool129,pool141,pool223,pool245]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead129, dead141, dead223, dead245])

def pool702 : List FTab := [63,258048,270273,532610,2130440,4260880,16531456]

set_option maxHeartbeats 0 in
theorem dead702 : fits 6 pool702 = false :=
  replay_node (cs := [pool142,pool246]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead142, dead246])

def pool703 : List FTab := [63,258048,270273,532610,2130440,16531716,16581648]

set_option maxHeartbeats 0 in
theorem dead703 : fits 6 pool703 = false :=
  replay_node (cs := [pool143,pool247]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead143, dead247])

def pool704 : List FTab := [63,258048,270273,532610,4260880,16531716,16548360]

set_option maxHeartbeats 0 in
theorem dead704 : fits 6 pool704 = false :=
  replay_node (cs := [pool143,pool248]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead143, dead248])

def pool705 : List FTab := [63,258048,270273,532610,6391320,16515072,16531716]

set_option maxHeartbeats 0 in
theorem dead705 : fits 6 pool705 = false :=
  replay_node (cs := [pool143,pool249]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead143, dead249])

def pool706 : List FTab := [63,258048,270273,532671,1065220,2130440,16581648]

set_option maxHeartbeats 0 in
theorem dead706 : fits 6 pool706 = false :=
  replay_node (cs := [pool144,pool224,pool374,pool375,pool380,pool389]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead144, dead224, dead374, dead375, dead380, dead389])

def pool707 : List FTab := [63,258048,270273,532671,1065220,4260880,16548360]

set_option maxHeartbeats 0 in
theorem dead707 : fits 6 pool707 = false :=
  replay_node (cs := [pool144,pool225,pool376,pool377,pool381,pool390]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead144, dead225, dead376, dead377, dead381, dead390])

def pool708 : List FTab := [63,258048,270273,532671,1065220,6391320,16515072]

set_option maxHeartbeats 0 in
theorem dead708 : fits 6 pool708 = false :=
  replay_node (cs := [pool144,pool226,pool250,pool378,pool379,pool382,pool391]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead144, dead226, dead250, dead378, dead379, dead382, dead391])

def pool709 : List FTab := [63,258048,270273,533122,1065220,4260880,16515072]

set_option maxHeartbeats 0 in
theorem dead709 : fits 6 pool709 = false :=
  replay_node (cs := [pool145,pool227,pool251]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead145, dead227, dead251])

def pool710 : List FTab := [63,258048,270273,533634,1065220,2130440,16515072]

set_option maxHeartbeats 0 in
theorem dead710 : fits 6 pool710 = false :=
  replay_node (cs := [pool146,pool228,pool252]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead146, dead228, dead252])

def pool711 : List FTab := [63,258048,270273,782466,1065220,6391320,16515072]

set_option maxHeartbeats 0 in
theorem dead711 : fits 6 pool711 = false :=
  replay_node (cs := [pool121,pool237]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead121, dead237])

def pool712 : List FTab := [63,258048,270273,1065220,2663050,4793490,16515072]

set_option maxHeartbeats 0 in
theorem dead712 : fits 6 pool712 = false :=
  replay_node (cs := [pool253,pool254]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead253, dead254])

def pool713 : List FTab := [63,258048,270335,532610,1065220,2130440,16581648]

set_option maxHeartbeats 0 in
theorem dead713 : fits 6 pool713 = false :=
  replay_node (cs := [pool148,pool256,pool383,pool384,pool389,pool399]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead148, dead256, dead383, dead384, dead389, dead399])

def pool714 : List FTab := [63,258048,270335,532610,1065220,4260880,16548360]

set_option maxHeartbeats 0 in
theorem dead714 : fits 6 pool714 = false :=
  replay_node (cs := [pool148,pool257,pool385,pool386,pool390,pool400]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead148, dead257, dead385, dead386, dead390, dead400])

def pool715 : List FTab := [63,258048,270335,532610,1065220,6391320,16515072]

set_option maxHeartbeats 0 in
theorem dead715 : fits 6 pool715 = false :=
  replay_node (cs := [pool148,pool258,pool259,pool387,pool388,pool391,pool401]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead148, dead258, dead259, dead387, dead388, dead391, dead401])

def pool716 : List FTab := [63,258048,286657,532610,2130440,4260880,16515072]

set_option maxHeartbeats 0 in
theorem dead716 : fits 6 pool716 = false :=
  replay_node (cs := [pool149,pool150,pool151,pool260,pool261,pool262]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead149, dead150, dead151, dead260, dead261, dead262])

def pool717 : List FTab := [63,258111,266305,532610,1068996,6391320,16515072]

set_option maxHeartbeats 0 in
theorem dead717 : fits 6 pool717 = false :=
  replay_node (cs := [pool167,pool184,pool392,pool393,pool394]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead167, dead184, dead392, dead393, dead394])

def pool718 : List FTab := [63,258111,270273,532610,1065220,2130440,16581648]

set_option maxHeartbeats 0 in
theorem dead718 : fits 6 pool718 = false :=
  replay_node (cs := [pool152,pool196,pool396,pool399]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead152, dead196, dead396, dead399])

def pool719 : List FTab := [63,258111,270273,532610,1065220,4260880,16548360]

set_option maxHeartbeats 0 in
theorem dead719 : fits 6 pool719 = false :=
  replay_node (cs := [pool152,pool202,pool397,pool400]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead152, dead202, dead397, dead400])

def pool720 : List FTab := [63,258111,270273,532610,1065220,6391320,16515072]

set_option maxHeartbeats 0 in
theorem dead720 : fits 6 pool720 = false :=
  replay_node (cs := [pool152,pool210,pool250,pool395,pool398,pool401]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead152, dead210, dead250, dead395, dead398, dead401])

def pool721 : List FTab := [63,258560,266305,532610,1068996,4260880,16515072]

set_option maxHeartbeats 0 in
theorem dead721 : fits 6 pool721 = false :=
  replay_node (cs := [pool159,pool185]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead159, dead185])

def pool722 : List FTab := [63,258560,270273,532610,1065220,4260880,16515072]

set_option maxHeartbeats 0 in
theorem dead722 : fits 6 pool722 = false :=
  replay_node (cs := [pool153,pool203,pool251]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead153, dead203, dead251])

def pool723 : List FTab := [63,259072,266305,532610,1068996,2130440,16515072]

set_option maxHeartbeats 0 in
theorem dead723 : fits 6 pool723 = false :=
  replay_node (cs := [pool158,pool186]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead158, dead186])

def pool724 : List FTab := [63,259072,270273,532610,1065220,2130440,16515072]

set_option maxHeartbeats 0 in
theorem dead724 : fits 6 pool724 = false :=
  replay_node (cs := [pool154,pool197,pool252]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead154, dead197, dead252])

def pool725 : List FTab := [63,266305,270273,532610,1065220,2355720,16581648]

set_option maxHeartbeats 0 in
theorem dead725 : fits 6 pool725 = false :=
  replay_node (cs := [pool218]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead218])

def pool726 : List FTab := [63,266305,270273,532610,1065220,4453392,16548360]

set_option maxHeartbeats 0 in
theorem dead726 : fits 6 pool726 = false :=
  replay_node (cs := [pool219]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead219])

def pool727 : List FTab := [63,266305,270273,532610,1065220,6551064,16515072]

set_option maxHeartbeats 0 in
theorem dead727 : fits 6 pool727 = false :=
  replay_node (cs := [pool170,pool220]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead170, dead220])

def pool728 : List FTab := [63,266305,270273,782466,1065220,6391320,16515072]

set_option maxHeartbeats 0 in
theorem dead728 : fits 6 pool728 = false :=
  replay_node (cs := [pool157,pool183,pool244]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead157, dead183, dead244])

def pool729 : List FTab := [63,266305,270273,782466,2130440,4260880,16531716]

set_option maxHeartbeats 0 in
theorem dead729 : fits 6 pool729 = false :=
  replay_node (cs := [pool157]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead157])

def pool730 : List FTab := [63,266305,532610,782466,1068996,6391320,16515072]

set_option maxHeartbeats 0 in
theorem dead730 : fits 6 pool730 = false :=
  replay_node (cs := [pool168,pool180]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead168, dead180])

def pool731 : List FTab := [63,266305,532610,1065220,1068996,6551064,16515072]

set_option maxHeartbeats 0 in
theorem dead731 : fits 6 pool731 = false :=
  replay_node (cs := [pool162]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead162])

def pool732 : List FTab := [63,266305,532610,1068996,2130440,4453392,16515135]

set_option maxHeartbeats 0 in
theorem dead732 : fits 6 pool732 = false :=
  replay_node (cs := [pool161,pool406,pool417]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead161, dead406, dead417])

def pool733 : List FTab := [63,266305,532610,1068996,2130440,4453392,16531716]

set_option maxHeartbeats 0 in
theorem dead733 : fits 6 pool733 = false :=
  replay_node (cs := [pool162]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead162])

def pool734 : List FTab := [63,266305,532610,1068996,2130440,4453392,16548360]

set_option maxHeartbeats 0 in
theorem dead734 : fits 6 pool734 = false :=
  replay_node (cs := [pool163]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead163])

def pool735 : List FTab := [63,266305,532610,1068996,2130440,4453392,16581648]

set_option maxHeartbeats 0 in
theorem dead735 : fits 6 pool735 = false :=
  replay_node (cs := [pool164]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead164])

def pool736 : List FTab := [63,266305,532610,1068996,2130440,4453392,16648224]

set_option maxHeartbeats 0 in
theorem dead736 : fits 6 pool736 = false :=
  replay_node (cs := [pool166]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead166])

def pool737 : List FTab := [63,266305,532610,1068996,2130440,4453439,16515072]

set_option maxHeartbeats 0 in
theorem dead737 : fits 6 pool737 = false :=
  replay_node (cs := [pool167,pool402,pool418]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead167, dead402, dead418])

def pool738 : List FTab := [63,266305,532610,1068996,2130440,4977810,16515072]

set_option maxHeartbeats 0 in
theorem dead738 : fits 6 pool738 = false :=
  replay_node (cs := [pool168,pool187]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead168, dead187])

def pool739 : List FTab := [63,266305,532610,1068996,2130440,6551064,16515072]

set_option maxHeartbeats 0 in
theorem dead739 : fits 6 pool739 = false :=
  replay_node (cs := [pool163]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead163])

def pool740 : List FTab := [63,266305,532610,1068996,2130495,4453392,16515072]

set_option maxHeartbeats 0 in
theorem dead740 : fits 6 pool740 = false :=
  replay_node (cs := [pool167,pool403,pool407,pool419]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead167, dead403, dead407, dead419])

def pool741 : List FTab := [63,266305,532610,1068996,2355720,4260880,16515135]

set_option maxHeartbeats 0 in
theorem dead741 : fits 6 pool741 = false :=
  replay_node (cs := [pool161,pool408,pool420]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead161, dead408, dead420])

def pool742 : List FTab := [63,266305,532610,1068996,2355720,4260880,16531716]

set_option maxHeartbeats 0 in
theorem dead742 : fits 6 pool742 = false :=
  replay_node (cs := [pool162]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead162])

def pool743 : List FTab := [63,266305,532610,1068996,2355720,4260880,16548360]

set_option maxHeartbeats 0 in
theorem dead743 : fits 6 pool743 = false :=
  replay_node (cs := [pool163]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead163])

def pool744 : List FTab := [63,266305,532610,1068996,2355720,4260880,16581648]

set_option maxHeartbeats 0 in
theorem dead744 : fits 6 pool744 = false :=
  replay_node (cs := [pool164]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead164])

def pool745 : List FTab := [63,266305,532610,1068996,2355720,4260880,16648224]

set_option maxHeartbeats 0 in
theorem dead745 : fits 6 pool745 = false :=
  replay_node (cs := [pool166]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead166])

def pool746 : List FTab := [63,266305,532610,1068996,2355720,4260927,16515072]

set_option maxHeartbeats 0 in
theorem dead746 : fits 6 pool746 = false :=
  replay_node (cs := [pool167,pool404,pool409,pool421]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead167, dead404, dead409, dead421])

def pool747 : List FTab := [63,266305,532610,1068996,2355720,4453392,16515072]

set_option maxHeartbeats 0 in
theorem dead747 : fits 6 pool747 = false :=
  replay_node (cs := [pool160]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead160])

def pool748 : List FTab := [63,266305,532610,1068996,2355720,4793490,16515072]

set_option maxHeartbeats 0 in
theorem dead748 : fits 6 pool748 = false :=
  replay_node (cs := [pool168,pool188]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead168, dead188])

def pool749 : List FTab := [63,266305,532610,1068996,2355720,6391320,16515072]

set_option maxHeartbeats 0 in
theorem dead749 : fits 6 pool749 = false :=
  replay_node (cs := [pool160]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead160])

def pool750 : List FTab := [63,266305,532610,1068996,2355720,6551064,16515072]

set_option maxHeartbeats 0 in
theorem dead750 : fits 6 pool750 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool751 : List FTab := [63,266305,532610,1068996,2355775,4260880,16515072]

set_option maxHeartbeats 0 in
theorem dead751 : fits 6 pool751 = false :=
  replay_node (cs := [pool167,pool405,pool422]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead167, dead405, dead422])

def pool752 : List FTab := [63,266305,532610,1068996,2663050,4453392,16515072]

set_option maxHeartbeats 0 in
theorem dead752 : fits 6 pool752 = false :=
  replay_node (cs := [pool168,pool187]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead168, dead187])

def pool753 : List FTab := [63,266305,532610,1068996,2880138,4260880,16515072]

set_option maxHeartbeats 0 in
theorem dead753 : fits 6 pool753 = false :=
  replay_node (cs := [pool168,pool188]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead168, dead188])

def pool754 : List FTab := [63,266305,532610,1068996,4260880,6551064,16515072]

set_option maxHeartbeats 0 in
theorem dead754 : fits 6 pool754 = false :=
  replay_node (cs := [pool164]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead164])

def pool755 : List FTab := [63,266305,532610,1068996,4453392,6391320,16515072]

set_option maxHeartbeats 0 in
theorem dead755 : fits 6 pool755 = false :=
  replay_node (cs := [pool160]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead160])

def pool756 : List FTab := [63,266305,532610,1068996,4453392,6551064,16515072]

set_option maxHeartbeats 0 in
theorem dead756 : fits 6 pool756 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool757 : List FTab := [63,266305,532610,1068996,6391320,6551064,16515072]

set_option maxHeartbeats 0 in
theorem dead757 : fits 6 pool757 = false :=
  replay_node (cs := [pool165]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead165])

def pool758 : List FTab := [63,266305,532610,1068996,6551064,8521760,16515072]

set_option maxHeartbeats 0 in
theorem dead758 : fits 6 pool758 = false :=
  replay_node (cs := [pool166]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead166])

def pool759 : List FTab := [63,266305,532610,1068996,6551064,16515072]

set_option maxHeartbeats 0 in
theorem dead759 : fits 6 pool759 = false :=
  replay_node (cs := [pool161,pool167,pool168,pool169,pool170,pool171,pool190]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead161, dead167, dead168, dead169, dead170, dead171, dead190])

def pool760 : List FTab := [63,266305,532610,1068996,6551064,16515072,16777215]

set_option maxHeartbeats 0 in
theorem dead760 : fits 6 pool760 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool761 : List FTab := [63,266305,532610,1069055,2130440,4453392,16515072]

set_option maxHeartbeats 0 in
theorem dead761 : fits 6 pool761 = false :=
  replay_node (cs := [pool169,pool402,pool403,pool410]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead169, dead402, dead403, dead410])

def pool762 : List FTab := [63,266305,532610,1069055,2355720,4260880,16515072]

set_option maxHeartbeats 0 in
theorem dead762 : fits 6 pool762 = false :=
  replay_node (cs := [pool169,pool404,pool405,pool411]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead169, dead404, dead405, dead411])

def pool763 : List FTab := [63,266305,532610,1335237,2130440,4453392,16515072]

set_option maxHeartbeats 0 in
theorem dead763 : fits 6 pool763 = false :=
  replay_node (cs := [pool170]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead170])

def pool764 : List FTab := [63,266305,532610,1335237,2355720,4260880,16515072]

set_option maxHeartbeats 0 in
theorem dead764 : fits 6 pool764 = false :=
  replay_node (cs := [pool170]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead170])

def pool765 : List FTab := [63,266305,532671,1068996,2130440,4453392,16515072]

set_option maxHeartbeats 0 in
theorem dead765 : fits 6 pool765 = false :=
  replay_node (cs := [pool171,pool406,pool407,pool410,pool423]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead171, dead406, dead407, dead410, dead423])

def pool766 : List FTab := [63,266305,532671,1068996,2355720,4260880,16515072]

set_option maxHeartbeats 0 in
theorem dead766 : fits 6 pool766 = false :=
  replay_node (cs := [pool171,pool408,pool409,pool411,pool424]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead171, dead408, dead409, dead411, dead424])

def pool767 : List FTab := [63,266305,782466,1065220,1068996,6391320,16515072]

set_option maxHeartbeats 0 in
theorem dead767 : fits 6 pool767 = false :=
  replay_node (cs := [pool177]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead177])

def pool768 : List FTab := [63,266305,782466,1068996,2130440,4260880,16515135]

set_option maxHeartbeats 0 in
theorem dead768 : fits 6 pool768 = false :=
  replay_node (cs := [pool176,pool415,pool425]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead176, dead415, dead425])

def pool769 : List FTab := [63,266305,782466,1068996,2130440,4260880,16531716]

set_option maxHeartbeats 0 in
theorem dead769 : fits 6 pool769 = false :=
  replay_node (cs := [pool177]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead177])

def pool770 : List FTab := [63,266305,782466,1068996,2130440,4260927,16515072]

set_option maxHeartbeats 0 in
theorem dead770 : fits 6 pool770 = false :=
  replay_node (cs := [pool178,pool412,pool413,pool426]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead178, dead412, dead413, dead426])

def pool771 : List FTab := [63,266305,782466,1068996,2130440,4453392,16515072]

set_option maxHeartbeats 0 in
theorem dead771 : fits 6 pool771 = false :=
  replay_node (cs := [pool179]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead179])

def pool772 : List FTab := [63,266305,782466,1068996,2130440,4793490,16515072]

set_option maxHeartbeats 0 in
theorem dead772 : fits 6 pool772 = false :=
  replay_node (cs := [pool180,pool188]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead180, dead188])

def pool773 : List FTab := [63,266305,782466,1068996,2130440,4977810,16515072]

set_option maxHeartbeats 0 in
theorem dead773 : fits 6 pool773 = false :=
  replay_node (cs := [pool181,pool189]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead181, dead189])

def pool774 : List FTab := [63,266305,782466,1068996,2130440,6391320,16515072]

set_option maxHeartbeats 0 in
theorem dead774 : fits 6 pool774 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool775 : List FTab := [63,266305,782466,1068996,2130495,4260880,16515072]

set_option maxHeartbeats 0 in
theorem dead775 : fits 6 pool775 = false :=
  replay_node (cs := [pool178,pool412,pool414,pool427]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead178, dead412, dead414, dead427])

def pool776 : List FTab := [63,266305,782466,1068996,2355720,4260880,16515072]

set_option maxHeartbeats 0 in
theorem dead776 : fits 6 pool776 = false :=
  replay_node (cs := [pool179]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead179])

def pool777 : List FTab := [63,266305,782466,1068996,2663050,4260880,16515072]

set_option maxHeartbeats 0 in
theorem dead777 : fits 6 pool777 = false :=
  replay_node (cs := [pool180,pool187]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead180, dead187])

def pool778 : List FTab := [63,266305,782466,1068996,2880138,4260880,16515072]

set_option maxHeartbeats 0 in
theorem dead778 : fits 6 pool778 = false :=
  replay_node (cs := [pool181,pool189]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead181, dead189])

def pool779 : List FTab := [63,266305,782466,1068996,4260880,6391320,16515072]

set_option maxHeartbeats 0 in
theorem dead779 : fits 6 pool779 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool780 : List FTab := [63,266305,782466,1068996,6391320,8521760,16515072]

set_option maxHeartbeats 0 in
theorem dead780 : fits 6 pool780 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool781 : List FTab := [63,266305,782466,1068996,6391320,16515072]

set_option maxHeartbeats 0 in
theorem dead781 : fits 6 pool781 = false :=
  replay_node (cs := [pool88,pool176,pool178,pool181,pool182,pool183,pool184,pool191]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead88, dead176, dead178, dead181, dead182, dead183, dead184, dead191])

def pool782 : List FTab := [63,266305,782466,1068996,6391320,16515072,16777215]

set_option maxHeartbeats 0 in
theorem dead782 : fits 6 pool782 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool783 : List FTab := [63,266305,782466,1069055,2130440,4260880,16515072]

set_option maxHeartbeats 0 in
theorem dead783 : fits 6 pool783 = false :=
  replay_node (cs := [pool182,pool413,pool414,pool416]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead182, dead413, dead414, dead416])

def pool784 : List FTab := [63,266305,782466,1335237,2130440,4260880,16515072]

set_option maxHeartbeats 0 in
theorem dead784 : fits 6 pool784 = false :=
  replay_node (cs := [pool183]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead183])

def pool785 : List FTab := [63,266305,782527,1068996,2130440,4260880,16515072]

set_option maxHeartbeats 0 in
theorem dead785 : fits 6 pool785 = false :=
  replay_node (cs := [pool184,pool415,pool416,pool428]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead184, dead415, dead416, dead428])

def pool786 : List FTab := [63,266367,532610,1068996,2130440,4453392,16515072]

set_option maxHeartbeats 0 in
theorem dead786 : fits 6 pool786 = false :=
  replay_node (cs := [pool190,pool417,pool418,pool419,pool423]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead190, dead417, dead418, dead419, dead423])

def pool787 : List FTab := [63,266367,532610,1068996,2355720,4260880,16515072]

set_option maxHeartbeats 0 in
theorem dead787 : fits 6 pool787 = false :=
  replay_node (cs := [pool190,pool420,pool421,pool422,pool424]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead190, dead420, dead421, dead422, dead424])

def pool788 : List FTab := [63,266367,782466,1068996,2130440,4260880,16515072]

set_option maxHeartbeats 0 in
theorem dead788 : fits 6 pool788 = false :=
  replay_node (cs := [pool191,pool425,pool426,pool427,pool428]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead191, dead425, dead426, dead427, dead428])

def pool789 : List FTab := [63,270273,532610,782466,1065220,2130440,16581648]

set_option maxHeartbeats 0 in
theorem dead789 : fits 6 pool789 = false :=
  replay_node (cs := [pool192,pool198,pool231]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead192, dead198, dead231])

def pool790 : List FTab := [63,270273,532610,782466,1065220,4260880,16548360]

set_option maxHeartbeats 0 in
theorem dead790 : fits 6 pool790 = false :=
  replay_node (cs := [pool192,pool204,pool234]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead192, dead204, dead234])

def pool791 : List FTab := [63,270273,532610,782466,1065220,6391320,16515072]

set_option maxHeartbeats 0 in
theorem dead791 : fits 6 pool791 = false :=
  replay_node (cs := [pool192,pool211,pool238]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead192, dead211, dead238])

def pool792 : List FTab := [63,270273,532610,1065220,2130440,2355720,16581648]

set_option maxHeartbeats 0 in
theorem dead792 : fits 6 pool792 = false :=
  replay_node (cs := [pool195]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead195])

def pool793 : List FTab := [63,270273,532610,1065220,2130440,4453392,16515135]

set_option maxHeartbeats 0 in
theorem dead793 : fits 6 pool793 = false :=
  replay_node (cs := [pool200,pool206,pool433,pool444]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead200, dead206, dead433, dead444])

def pool794 : List FTab := [63,270273,532610,1065220,2130440,4453392,16548360]

set_option maxHeartbeats 0 in
theorem dead794 : fits 6 pool794 = false :=
  replay_node (cs := [pool207]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead207])

def pool795 : List FTab := [63,270273,532610,1065220,2130440,4453392,16581648]

set_option maxHeartbeats 0 in
theorem dead795 : fits 6 pool795 = false :=
  replay_node (cs := [pool201,pool208]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead201, dead208])

def pool796 : List FTab := [63,270273,532610,1065220,2130440,4453439,16515072]

set_option maxHeartbeats 0 in
theorem dead796 : fits 6 pool796 = false :=
  replay_node (cs := [pool202,pool210,pool429,pool445]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead202, dead210, dead429, dead445])

def pool797 : List FTab := [63,270273,532610,1065220,2130440,4977810,16515072]

set_option maxHeartbeats 0 in
theorem dead797 : fits 6 pool797 = false :=
  replay_node (cs := [pool204,pool211,pool253]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead204, dead211, dead253])

def pool798 : List FTab := [63,270273,532610,1065220,2130440,6551064,16515072]

set_option maxHeartbeats 0 in
theorem dead798 : fits 6 pool798 = false :=
  replay_node (cs := [pool207]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead207])

def pool799 : List FTab := [63,270273,532610,1065220,2130495,4453392,16515072]

set_option maxHeartbeats 0 in
theorem dead799 : fits 6 pool799 = false :=
  replay_node (cs := [pool200,pool210,pool430,pool434,pool446]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead200, dead210, dead430, dead434, dead446])

def pool800 : List FTab := [63,270273,532610,1065220,2355720,4260880,16515135]

set_option maxHeartbeats 0 in
theorem dead800 : fits 6 pool800 = false :=
  replay_node (cs := [pool194,pool206,pool435,pool447]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead194, dead206, dead435, dead447])

def pool801 : List FTab := [63,270273,532610,1065220,2355720,4260880,16548360]

set_option maxHeartbeats 0 in
theorem dead801 : fits 6 pool801 = false :=
  replay_node (cs := [pool195,pool207]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead195, dead207])

def pool802 : List FTab := [63,270273,532610,1065220,2355720,4260880,16581648]

set_option maxHeartbeats 0 in
theorem dead802 : fits 6 pool802 = false :=
  replay_node (cs := [pool208]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead208])

def pool803 : List FTab := [63,270273,532610,1065220,2355720,4260927,16515072]

set_option maxHeartbeats 0 in
theorem dead803 : fits 6 pool803 = false :=
  replay_node (cs := [pool194,pool210,pool431,pool436,pool448]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead194, dead210, dead431, dead436, dead448])

def pool804 : List FTab := [63,270273,532610,1065220,2355720,4453392,16515072]

set_option maxHeartbeats 0 in
theorem dead804 : fits 6 pool804 = false :=
  replay_node (cs := [pool205]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead205])

def pool805 : List FTab := [63,270273,532610,1065220,2355720,4793490,16515072]

set_option maxHeartbeats 0 in
theorem dead805 : fits 6 pool805 = false :=
  replay_node (cs := [pool211,pool254]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead211, dead254])

def pool806 : List FTab := [63,270273,532610,1065220,2355720,6391320,16515072]

set_option maxHeartbeats 0 in
theorem dead806 : fits 6 pool806 = false :=
  replay_node (cs := [pool195,pool205]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead195, dead205])

def pool807 : List FTab := [63,270273,532610,1065220,2355720,6551064,16515072]

set_option maxHeartbeats 0 in
theorem dead807 : fits 6 pool807 = false :=
  replay_node (cs := [pool120]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead120])

def pool808 : List FTab := [63,270273,532610,1065220,2355720,8521760,16581648]

set_option maxHeartbeats 0 in
theorem dead808 : fits 6 pool808 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool809 : List FTab := [63,270273,532610,1065220,2355720,16515072,16581648]

set_option maxHeartbeats 0 in
theorem dead809 : fits 6 pool809 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool810 : List FTab := [63,270273,532610,1065220,2355720,16581648]

set_option maxHeartbeats 0 in
theorem dead810 : fits 6 pool810 = false :=
  replay_node (cs := [pool118,pool194,pool196,pool198,pool212,pool221,pool224,pool256]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead118, dead194, dead196, dead198, dead212, dead221, dead224, dead256])

def pool811 : List FTab := [63,270273,532610,1065220,2355720,16581648,16777215]

set_option maxHeartbeats 0 in
theorem dead811 : fits 6 pool811 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool812 : List FTab := [63,270273,532610,1065220,2355775,4260880,16515072]

set_option maxHeartbeats 0 in
theorem dead812 : fits 6 pool812 = false :=
  replay_node (cs := [pool196,pool210,pool432,pool449]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead196, dead210, dead432, dead449])

def pool813 : List FTab := [63,270273,532610,1065220,2663050,4453392,16515072]

set_option maxHeartbeats 0 in
theorem dead813 : fits 6 pool813 = false :=
  replay_node (cs := [pool211,pool253]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead211, dead253])

def pool814 : List FTab := [63,270273,532610,1065220,2880138,4260880,16515072]

set_option maxHeartbeats 0 in
theorem dead814 : fits 6 pool814 = false :=
  replay_node (cs := [pool198,pool211,pool254]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead198, dead211, dead254])

def pool815 : List FTab := [63,270273,532610,1065220,4260880,4453392,16548360]

set_option maxHeartbeats 0 in
theorem dead815 : fits 6 pool815 = false :=
  replay_node (cs := [pool201]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead201])

def pool816 : List FTab := [63,270273,532610,1065220,4260880,6551064,16515072]

set_option maxHeartbeats 0 in
theorem dead816 : fits 6 pool816 = false :=
  replay_node (cs := [pool208]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead208])

def pool817 : List FTab := [63,270273,532610,1065220,4453392,6391320,16515072]

set_option maxHeartbeats 0 in
theorem dead817 : fits 6 pool817 = false :=
  replay_node (cs := [pool201,pool205]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead201, dead205])

def pool818 : List FTab := [63,270273,532610,1065220,4453392,6551064,16515072]

set_option maxHeartbeats 0 in
theorem dead818 : fits 6 pool818 = false :=
  replay_node (cs := [pool120]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead120])

def pool819 : List FTab := [63,270273,532610,1065220,4453392,8521760,16548360]

set_option maxHeartbeats 0 in
theorem dead819 : fits 6 pool819 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool820 : List FTab := [63,270273,532610,1065220,4453392,16515072,16548360]

set_option maxHeartbeats 0 in
theorem dead820 : fits 6 pool820 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool821 : List FTab := [63,270273,532610,1065220,4453392,16548360]

set_option maxHeartbeats 0 in
theorem dead821 : fits 6 pool821 = false :=
  replay_node (cs := [pool119,pool200,pool202,pool204,pool213,pool222,pool225,pool257]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead119, dead200, dead202, dead204, dead213, dead222, dead225, dead257])

def pool822 : List FTab := [63,270273,532610,1065220,4453392,16548360,16777215]

set_option maxHeartbeats 0 in
theorem dead822 : fits 6 pool822 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool823 : List FTab := [63,270273,532610,1065220,6391320,6551064,16515072]

set_option maxHeartbeats 0 in
theorem dead823 : fits 6 pool823 = false :=
  replay_node (cs := [pool209]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead209])

def pool824 : List FTab := [63,270273,532610,1065220,6551064,8521760,16515072]

set_option maxHeartbeats 0 in
theorem dead824 : fits 6 pool824 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool825 : List FTab := [63,270273,532610,1065220,6551064,16515072]

set_option maxHeartbeats 0 in
theorem dead825 : fits 6 pool825 = false :=
  replay_node (cs := [pool120,pool206,pool210,pool211,pool214,pool223,pool226,pool258]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead120, dead206, dead210, dead211, dead214, dead223, dead226, dead258])

def pool826 : List FTab := [63,270273,532610,1065220,6551064,16515072,16777215]

set_option maxHeartbeats 0 in
theorem dead826 : fits 6 pool826 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool827 : List FTab := [63,270273,532610,1065279,2130440,4453392,16515072]

set_option maxHeartbeats 0 in
theorem dead827 : fits 6 pool827 = false :=
  replay_node (cs := [pool213,pool214,pool429,pool430,pool437]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead213, dead214, dead429, dead430, dead437])

def pool828 : List FTab := [63,270273,532610,1065279,2355720,4260880,16515072]

set_option maxHeartbeats 0 in
theorem dead828 : fits 6 pool828 = false :=
  replay_node (cs := [pool212,pool214,pool431,pool432,pool438]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead212, dead214, dead431, dead432, dead438])

def pool829 : List FTab := [63,270273,532610,1068996,2130440,4453392,16515072]

set_option maxHeartbeats 0 in
theorem dead829 : fits 6 pool829 = false :=
  replay_node (cs := [pool216,pool217]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead216, dead217])

def pool830 : List FTab := [63,270273,532610,1068996,2355720,4260880,16515072]

set_option maxHeartbeats 0 in
theorem dead830 : fits 6 pool830 = false :=
  replay_node (cs := [pool215,pool217]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead215, dead217])

def pool831 : List FTab := [63,270273,532610,1331525,2130440,4453392,16515072]

set_option maxHeartbeats 0 in
theorem dead831 : fits 6 pool831 = false :=
  replay_node (cs := [pool219,pool220]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead219, dead220])

def pool832 : List FTab := [63,270273,532610,1331525,2355720,4260880,16515072]

set_option maxHeartbeats 0 in
theorem dead832 : fits 6 pool832 = false :=
  replay_node (cs := [pool218,pool220]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead218, dead220])

def pool833 : List FTab := [63,270273,532610,1335237,2130440,4453392,16515072]

set_option maxHeartbeats 0 in
theorem dead833 : fits 6 pool833 = false :=
  replay_node (cs := [pool131,pool222,pool223]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead131, dead222, dead223])

def pool834 : List FTab := [63,270273,532610,1335237,2355720,4260880,16515072]

set_option maxHeartbeats 0 in
theorem dead834 : fits 6 pool834 = false :=
  replay_node (cs := [pool130,pool221,pool223]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead130, dead221, dead223])

def pool835 : List FTab := [63,270273,532671,1065220,2130440,4453392,16515072]

set_option maxHeartbeats 0 in
theorem dead835 : fits 6 pool835 = false :=
  replay_node (cs := [pool225,pool226,pool433,pool434,pool437,pool450]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead225, dead226, dead433, dead434, dead437, dead450])

def pool836 : List FTab := [63,270273,532671,1065220,2355720,4260880,16515072]

set_option maxHeartbeats 0 in
theorem dead836 : fits 6 pool836 = false :=
  replay_node (cs := [pool224,pool226,pool435,pool436,pool438,pool451]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead224, dead226, dead435, dead436, dead438, dead451])

def pool837 : List FTab := [63,270273,782466,1065220,2130440,4260880,16515135]

set_option maxHeartbeats 0 in
theorem dead837 : fits 6 pool837 = false :=
  replay_node (cs := [pool235,pool442,pool452]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead235, dead442, dead452])

def pool838 : List FTab := [63,270273,782466,1065220,2130440,4260927,16515072]

set_option maxHeartbeats 0 in
theorem dead838 : fits 6 pool838 = false :=
  replay_node (cs := [pool236,pool439,pool440,pool453]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead236, dead439, dead440, dead453])

def pool839 : List FTab := [63,270273,782466,1065220,2130440,4453392,16515072]

set_option maxHeartbeats 0 in
theorem dead839 : fits 6 pool839 = false :=
  replay_node (cs := [pool237]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead237])

def pool840 : List FTab := [63,270273,782466,1065220,2130440,4793490,16515072]

set_option maxHeartbeats 0 in
theorem dead840 : fits 6 pool840 = false :=
  replay_node (cs := [pool234,pool238,pool254]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead234, dead238, dead254])

def pool841 : List FTab := [63,270273,782466,1065220,2130440,4977810,16515072]

set_option maxHeartbeats 0 in
theorem dead841 : fits 6 pool841 = false :=
  replay_node (cs := [pool239,pool255]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead239, dead255])

def pool842 : List FTab := [63,270273,782466,1065220,2130440,6391320,16515072]

set_option maxHeartbeats 0 in
theorem dead842 : fits 6 pool842 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool843 : List FTab := [63,270273,782466,1065220,2130440,16515072,16581648]

set_option maxHeartbeats 0 in
theorem dead843 : fits 6 pool843 = false :=
  replay_node (cs := [pool240,pool241,pool247]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead240, dead241, dead247])

def pool844 : List FTab := [63,270273,782466,1065220,2130495,4260880,16515072]

set_option maxHeartbeats 0 in
theorem dead844 : fits 6 pool844 = false :=
  replay_node (cs := [pool236,pool439,pool441,pool454]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead236, dead439, dead441, dead454])

def pool845 : List FTab := [63,270273,782466,1065220,2355720,4260880,16515072]

set_option maxHeartbeats 0 in
theorem dead845 : fits 6 pool845 = false :=
  replay_node (cs := [pool237]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead237])

def pool846 : List FTab := [63,270273,782466,1065220,2663050,4260880,16515072]

set_option maxHeartbeats 0 in
theorem dead846 : fits 6 pool846 = false :=
  replay_node (cs := [pool231,pool238,pool253]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead231, dead238, dead253])

def pool847 : List FTab := [63,270273,782466,1065220,2880138,4260880,16515072]

set_option maxHeartbeats 0 in
theorem dead847 : fits 6 pool847 = false :=
  replay_node (cs := [pool239,pool255]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead239, dead255])

def pool848 : List FTab := [63,270273,782466,1065220,4260880,6391320,16515072]

set_option maxHeartbeats 0 in
theorem dead848 : fits 6 pool848 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool849 : List FTab := [63,270273,782466,1065220,4260880,16515072,16548360]

set_option maxHeartbeats 0 in
theorem dead849 : fits 6 pool849 = false :=
  replay_node (cs := [pool240,pool241,pool248]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead240, dead241, dead248])

def pool850 : List FTab := [63,270273,782466,1065220,6391320,8521760,16515072]

set_option maxHeartbeats 0 in
theorem dead850 : fits 6 pool850 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool851 : List FTab := [63,270273,782466,1065220,6391320,16515072]

set_option maxHeartbeats 0 in
theorem dead851 : fits 6 pool851 = false :=
  replay_node (cs := [pool89,pool121,pool235,pool236,pool239,pool240,pool242,pool245,pool249,pool250,pool259]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead89, dead121, dead235, dead236, dead239, dead240, dead242, dead245, dead249, dead250, dead259])

def pool852 : List FTab := [63,270273,782466,1065220,6391320,16515072,16777215]

set_option maxHeartbeats 0 in
theorem dead852 : fits 6 pool852 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool853 : List FTab := [63,270273,782466,1065279,2130440,4260880,16515072]

set_option maxHeartbeats 0 in
theorem dead853 : fits 6 pool853 = false :=
  replay_node (cs := [pool242,pool440,pool441,pool443]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead242, dead440, dead441, dead443])

def pool854 : List FTab := [63,270273,782466,1068996,2130440,4260880,16515072]

set_option maxHeartbeats 0 in
theorem dead854 : fits 6 pool854 = false :=
  replay_node (cs := [pool243]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead243])

def pool855 : List FTab := [63,270273,782466,1331525,2130440,4260880,16515072]

set_option maxHeartbeats 0 in
theorem dead855 : fits 6 pool855 = false :=
  replay_node (cs := [pool244]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead244])

def pool856 : List FTab := [63,270273,782466,1335237,2130440,4260880,16515072]

set_option maxHeartbeats 0 in
theorem dead856 : fits 6 pool856 = false :=
  replay_node (cs := [pool245]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead245])

def pool857 : List FTab := [63,270273,782466,2130440,4260880,16515072,16531716]

set_option maxHeartbeats 0 in
theorem dead857 : fits 6 pool857 = false :=
  replay_node (cs := [pool247,pool248,pool249]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead247, dead248, dead249])

def pool858 : List FTab := [63,270273,782527,1065220,2130440,4260880,16515072]

set_option maxHeartbeats 0 in
theorem dead858 : fits 6 pool858 = false :=
  replay_node (cs := [pool250,pool442,pool443,pool455]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead250, dead442, dead443, dead455])

def pool859 : List FTab := [63,270335,532610,1065220,2130440,4453392,16515072]

set_option maxHeartbeats 0 in
theorem dead859 : fits 6 pool859 = false :=
  replay_node (cs := [pool257,pool258,pool444,pool445,pool446,pool450]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead257, dead258, dead444, dead445, dead446, dead450])

def pool860 : List FTab := [63,270335,532610,1065220,2355720,4260880,16515072]

set_option maxHeartbeats 0 in
theorem dead860 : fits 6 pool860 = false :=
  replay_node (cs := [pool256,pool258,pool447,pool448,pool449,pool451]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead256, dead258, dead447, dead448, dead449, dead451])

def pool861 : List FTab := [63,270335,782466,1065220,2130440,4260880,16515072]

set_option maxHeartbeats 0 in
theorem dead861 : fits 6 pool861 = false :=
  replay_node (cs := [pool259,pool452,pool453,pool454,pool455]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead259, dead452, dead453, dead454, dead455])

def pool862 : List FTab := [575,4032,258048,266305,532610,1065220,16581648]

set_option maxHeartbeats 0 in
theorem dead862 : fits 6 pool862 = false :=
  replay_node (cs := [pool264]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead264])

def pool863 : List FTab := [575,4032,258048,266305,532610,4260880,16531716]

set_option maxHeartbeats 0 in
theorem dead863 : fits 6 pool863 = false :=
  replay_node (cs := [pool263]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead263])

def pool864 : List FTab := [575,4032,266305,532610,1065220,4453392,16515072]

set_option maxHeartbeats 0 in
theorem dead864 : fits 6 pool864 = false :=
  replay_node (cs := [pool265,pool267]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead265, dead267])

def pool865 : List FTab := [575,4032,266305,782466,1065220,4260880,16515072]

set_option maxHeartbeats 0 in
theorem dead865 : fits 6 pool865 = false :=
  replay_node (cs := [pool263,pool266,pool268]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead263, dead266, dead268])

def pool866 : List FTab := [575,258048,266305,532610,1068996,4260880,16515072]

set_option maxHeartbeats 0 in
theorem dead866 : fits 6 pool866 = false :=
  replay_node (cs := [pool265,pool266]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead265, dead266])

def pool867 : List FTab := [575,258048,270273,532610,1065220,4260880,16515072]

set_option maxHeartbeats 0 in
theorem dead867 : fits 6 pool867 = false :=
  replay_node (cs := [pool264,pool267,pool268]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead264, dead267, dead268])

def pool868 : List FTab := [1087,4032,258048,266305,532610,1065220,16548360]

set_option maxHeartbeats 0 in
theorem dead868 : fits 6 pool868 = false :=
  replay_node (cs := [pool270]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead270])

def pool869 : List FTab := [1087,4032,258048,266305,532610,2130440,16531716]

set_option maxHeartbeats 0 in
theorem dead869 : fits 6 pool869 = false :=
  replay_node (cs := [pool269]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead269])

def pool870 : List FTab := [1087,4032,266305,532610,1065220,2355720,16515072]

set_option maxHeartbeats 0 in
theorem dead870 : fits 6 pool870 = false :=
  replay_node (cs := [pool271,pool273]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead271, dead273])

def pool871 : List FTab := [1087,4032,266305,782466,1065220,2130440,16515072]

set_option maxHeartbeats 0 in
theorem dead871 : fits 6 pool871 = false :=
  replay_node (cs := [pool269,pool272,pool274]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead269, dead272, dead274])

def pool872 : List FTab := [1087,258048,266305,532610,1068996,2130440,16515072]

set_option maxHeartbeats 0 in
theorem dead872 : fits 6 pool872 = false :=
  replay_node (cs := [pool271,pool272]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead271, dead272])

def pool873 : List FTab := [1087,258048,270273,532610,1065220,2130440,16515072]

set_option maxHeartbeats 0 in
theorem dead873 : fits 6 pool873 = false :=
  replay_node (cs := [pool270,pool273,pool274]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead270, dead273, dead274])

def pool874 : List FTab := [1599,4032,258048,266305,532610,1065220,16515072]

set_option maxHeartbeats 0 in
theorem dead874 : fits 6 pool874 = false :=
  replay_node (cs := [pool275,pool276,pool277,pool278]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead275, dead276, dead277, dead278])

def pool875 : List FTab := [4032,16447,258048,266305,532610,2130440,16581648]

set_option maxHeartbeats 0 in
theorem dead875 : fits 6 pool875 = false :=
  replay_node (cs := [pool280,pool281,pool357]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead280, dead281, dead357])

def pool876 : List FTab := [4032,16447,258048,266305,532610,4260880,16548360]

set_option maxHeartbeats 0 in
theorem dead876 : fits 6 pool876 = false :=
  replay_node (cs := [pool280,pool282,pool358]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead280, dead282, dead358])

def pool877 : List FTab := [4032,16447,258048,266305,532610,6391320,16515072]

set_option maxHeartbeats 0 in
theorem dead877 : fits 6 pool877 = false :=
  replay_node (cs := [pool280,pool283,pool284,pool359]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead280, dead283, dead284, dead359])

def pool878 : List FTab := [4032,16447,266305,532610,2130440,4453392,16515072]

set_option maxHeartbeats 0 in
theorem dead878 : fits 6 pool878 = false :=
  replay_node (cs := [pool282,pool283,pool360]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead282, dead283, dead360])

def pool879 : List FTab := [4032,16447,266305,532610,2355720,4260880,16515072]

set_option maxHeartbeats 0 in
theorem dead879 : fits 6 pool879 = false :=
  replay_node (cs := [pool281,pool283,pool361]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead281, dead283, dead361])

def pool880 : List FTab := [4032,16447,266305,782466,2130440,4260880,16515072]

set_option maxHeartbeats 0 in
theorem dead880 : fits 6 pool880 = false :=
  replay_node (cs := [pool284,pool362]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead284, dead362])

def pool881 : List FTab := [4032,20543,266305,532610,2130440,4260880,16515072]

set_option maxHeartbeats 0 in
theorem dead881 : fits 6 pool881 = false :=
  replay_node (cs := [pool285,pool286,pool287,pool363]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead285, dead286, dead287, dead363])

def pool882 : List FTab := [4032,258048,266305,532610,1065279,2130495,16581648]

set_option maxHeartbeats 0 in
theorem dead882 : fits 6 pool882 = false :=
  replay_node (cs := [pool302,pool371]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead302, dead371])

def pool883 : List FTab := [4032,258048,266305,532610,1065279,4260927,16548360]

set_option maxHeartbeats 0 in
theorem dead883 : fits 6 pool883 = false :=
  replay_node (cs := [pool303,pool372]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead303, dead372])

def pool884 : List FTab := [4032,258048,266305,532610,1065279,6391359,16515072]

set_option maxHeartbeats 0 in
theorem dead884 : fits 6 pool884 = false :=
  replay_node (cs := [pool304,pool311,pool364,pool373]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead304, dead311, dead364, dead373])

def pool885 : List FTab := [4032,258048,266305,532610,2130495,4260927,16531716]

set_option maxHeartbeats 0 in
theorem dead885 : fits 6 pool885 = false :=
  replay_node (cs := [pool312]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead312])

def pool886 : List FTab := [4032,258048,266305,532671,1065220,2130440,16581695]

set_option maxHeartbeats 0 in
theorem dead886 : fits 6 pool886 = false :=
  replay_node (cs := [pool288,pool305,pool374]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead288, dead305, dead374])

def pool887 : List FTab := [4032,258048,266305,532671,1065220,2130495,16581648]

set_option maxHeartbeats 0 in
theorem dead887 : fits 6 pool887 = false :=
  replay_node (cs := [pool288,pool375]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead288, dead375])

def pool888 : List FTab := [4032,258048,266305,532671,1065220,4260880,16548415]

set_option maxHeartbeats 0 in
theorem dead888 : fits 6 pool888 = false :=
  replay_node (cs := [pool288,pool306,pool376]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead288, dead306, dead376])

def pool889 : List FTab := [4032,258048,266305,532671,1065220,4260927,16548360]

set_option maxHeartbeats 0 in
theorem dead889 : fits 6 pool889 = false :=
  replay_node (cs := [pool288,pool377]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead288, dead377])

def pool890 : List FTab := [4032,258048,266305,532671,1065220,6391320,16515135]

set_option maxHeartbeats 0 in
theorem dead890 : fits 6 pool890 = false :=
  replay_node (cs := [pool288,pool290,pool307,pool313,pool365,pool378]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead288, dead290, dead307, dead313, dead365, dead378])

def pool891 : List FTab := [4032,258048,266305,532671,1065220,6391359,16515072]

set_option maxHeartbeats 0 in
theorem dead891 : fits 6 pool891 = false :=
  replay_node (cs := [pool288,pool291,pool366,pool379]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead288, dead291, dead366, dead379])

def pool892 : List FTab := [4032,258048,266305,532671,1065279,2130440,16581648]

set_option maxHeartbeats 0 in
theorem dead892 : fits 6 pool892 = false :=
  replay_node (cs := [pool289,pool308,pool380]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead289, dead308, dead380])

def pool893 : List FTab := [4032,258048,266305,532671,1065279,4260880,16548360]

set_option maxHeartbeats 0 in
theorem dead893 : fits 6 pool893 = false :=
  replay_node (cs := [pool289,pool309,pool381]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead289, dead309, dead381])

def pool894 : List FTab := [4032,258048,266305,532671,1065279,6391320,16515072]

set_option maxHeartbeats 0 in
theorem dead894 : fits 6 pool894 = false :=
  replay_node (cs := [pool289,pool290,pool310,pool314,pool367,pool382]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead289, dead290, dead310, dead314, dead367, dead382])

def pool895 : List FTab := [4032,258048,266305,532671,2130440,4260880,16531775]

set_option maxHeartbeats 0 in
theorem dead895 : fits 6 pool895 = false :=
  replay_node (cs := [pool290,pool315]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead290, dead315])

def pool896 : List FTab := [4032,258048,266305,532671,2130440,4260927,16531716]

set_option maxHeartbeats 0 in
theorem dead896 : fits 6 pool896 = false :=
  replay_node (cs := [pool291]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead291])

def pool897 : List FTab := [4032,258048,266305,532671,2130495,4260880,16531716]

set_option maxHeartbeats 0 in
theorem dead897 : fits 6 pool897 = false :=
  replay_node (cs := [pool291]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead291])

def pool898 : List FTab := [4032,258048,266367,532610,1065220,2130440,16581695]

set_option maxHeartbeats 0 in
theorem dead898 : fits 6 pool898 = false :=
  replay_node (cs := [pool292,pool316,pool383]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead292, dead316, dead383])

def pool899 : List FTab := [4032,258048,266367,532610,1065220,2130495,16581648]

set_option maxHeartbeats 0 in
theorem dead899 : fits 6 pool899 = false :=
  replay_node (cs := [pool292,pool317,pool384]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead292, dead317, dead384])

def pool900 : List FTab := [4032,258048,266367,532610,1065220,4260880,16548415]

set_option maxHeartbeats 0 in
theorem dead900 : fits 6 pool900 = false :=
  replay_node (cs := [pool292,pool318,pool385]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead292, dead318, dead385])

def pool901 : List FTab := [4032,258048,266367,532610,1065220,4260927,16548360]

set_option maxHeartbeats 0 in
theorem dead901 : fits 6 pool901 = false :=
  replay_node (cs := [pool292,pool319,pool386]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead292, dead319, dead386])

def pool902 : List FTab := [4032,258048,266367,532610,1065220,6391320,16515135]

set_option maxHeartbeats 0 in
theorem dead902 : fits 6 pool902 = false :=
  replay_node (cs := [pool292,pool294,pool320,pool328,pool368,pool387]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead292, dead294, dead320, dead328, dead368, dead387])

def pool903 : List FTab := [4032,258048,266367,532610,1065220,6391359,16515072]

set_option maxHeartbeats 0 in
theorem dead903 : fits 6 pool903 = false :=
  replay_node (cs := [pool292,pool295,pool321,pool329,pool369,pool388]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead292, dead295, dead321, dead329, dead369, dead388])

def pool904 : List FTab := [4032,258048,266367,532610,1065279,2130440,16581648]

set_option maxHeartbeats 0 in
theorem dead904 : fits 6 pool904 = false :=
  replay_node (cs := [pool293,pool322]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead293, dead322])

def pool905 : List FTab := [4032,258048,266367,532610,1065279,4260880,16548360]

set_option maxHeartbeats 0 in
theorem dead905 : fits 6 pool905 = false :=
  replay_node (cs := [pool293,pool323]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead293, dead323])

def pool906 : List FTab := [4032,258048,266367,532610,1065279,6391320,16515072]

set_option maxHeartbeats 0 in
theorem dead906 : fits 6 pool906 = false :=
  replay_node (cs := [pool293,pool294,pool324,pool330]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead293, dead294, dead324, dead330])

def pool907 : List FTab := [4032,258048,266367,532610,2130440,4260880,16531775]

set_option maxHeartbeats 0 in
theorem dead907 : fits 6 pool907 = false :=
  replay_node (cs := [pool294,pool331]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead294, dead331])

def pool908 : List FTab := [4032,258048,266367,532610,2130440,4260927,16531716]

set_option maxHeartbeats 0 in
theorem dead908 : fits 6 pool908 = false :=
  replay_node (cs := [pool295,pool332]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead295, dead332])

def pool909 : List FTab := [4032,258048,266367,532610,2130495,4260880,16531716]

set_option maxHeartbeats 0 in
theorem dead909 : fits 6 pool909 = false :=
  replay_node (cs := [pool295,pool333]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead295, dead333])

def pool910 : List FTab := [4032,258048,266367,532671,1065220,2130440,16581648]

set_option maxHeartbeats 0 in
theorem dead910 : fits 6 pool910 = false :=
  replay_node (cs := [pool296,pool325,pool389]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead296, dead325, dead389])

def pool911 : List FTab := [4032,258048,266367,532671,1065220,4260880,16548360]

set_option maxHeartbeats 0 in
theorem dead911 : fits 6 pool911 = false :=
  replay_node (cs := [pool296,pool326,pool390]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead296, dead326, dead390])

def pool912 : List FTab := [4032,258048,266367,532671,1065220,6391320,16515072]

set_option maxHeartbeats 0 in
theorem dead912 : fits 6 pool912 = false :=
  replay_node (cs := [pool296,pool297,pool327,pool334,pool370,pool391]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead296, dead297, dead327, dead334, dead370, dead391])

def pool913 : List FTab := [4032,258048,266367,532671,2130440,4260880,16531716]

set_option maxHeartbeats 0 in
theorem dead913 : fits 6 pool913 = false :=
  replay_node (cs := [pool297,pool335]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead297, dead335])

def pool914 : List FTab := [4032,258111,266305,532610,1065220,6391320,16515135]

set_option maxHeartbeats 0 in
theorem dead914 : fits 6 pool914 = false :=
  replay_node (cs := [pool299,pool313,pool392,pool395]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead299, dead313, dead392, dead395])

def pool915 : List FTab := [4032,258111,266305,532610,1065279,2130440,16581648]

set_option maxHeartbeats 0 in
theorem dead915 : fits 6 pool915 = false :=
  replay_node (cs := [pool298,pool302,pool396]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead298, dead302, dead396])

def pool916 : List FTab := [4032,258111,266305,532610,1065279,4260880,16548360]

set_option maxHeartbeats 0 in
theorem dead916 : fits 6 pool916 = false :=
  replay_node (cs := [pool298,pool303,pool397]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead298, dead303, dead397])

def pool917 : List FTab := [4032,258111,266305,532610,1065279,6391320,16515072]

set_option maxHeartbeats 0 in
theorem dead917 : fits 6 pool917 = false :=
  replay_node (cs := [pool298,pool299,pool304,pool314,pool393,pool398]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead298, dead299, dead304, dead314, dead393, dead398])

def pool918 : List FTab := [4032,258111,266305,532610,2130440,4260880,16531775]

set_option maxHeartbeats 0 in
theorem dead918 : fits 6 pool918 = false :=
  replay_node (cs := [pool299,pool315]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead299, dead315])

def pool919 : List FTab := [4032,258111,266367,532610,1065220,2130440,16581648]

set_option maxHeartbeats 0 in
theorem dead919 : fits 6 pool919 = false :=
  replay_node (cs := [pool300,pool317,pool399]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead300, dead317, dead399])

def pool920 : List FTab := [4032,258111,266367,532610,1065220,4260880,16548360]

set_option maxHeartbeats 0 in
theorem dead920 : fits 6 pool920 = false :=
  replay_node (cs := [pool300,pool319,pool400]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead300, dead319, dead400])

def pool921 : List FTab := [4032,258111,266367,532610,1065220,6391320,16515072]

set_option maxHeartbeats 0 in
theorem dead921 : fits 6 pool921 = false :=
  replay_node (cs := [pool300,pool301,pool321,pool334,pool394,pool401]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead300, dead301, dead321, dead334, dead394, dead401])

def pool922 : List FTab := [4032,258111,266367,532610,2130440,4260880,16531716]

set_option maxHeartbeats 0 in
theorem dead922 : fits 6 pool922 = false :=
  replay_node (cs := [pool301,pool335]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead301, dead335])

def pool923 : List FTab := [4032,266305,532610,1065279,2130440,4453439,16515072]

set_option maxHeartbeats 0 in
theorem dead923 : fits 6 pool923 = false :=
  replay_node (cs := [pool303,pool304,pool402,pool429]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead303, dead304, dead402, dead429])

def pool924 : List FTab := [4032,266305,532610,1065279,2130495,4453392,16515072]

set_option maxHeartbeats 0 in
theorem dead924 : fits 6 pool924 = false :=
  replay_node (cs := [pool304,pool403,pool430]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead304, dead403, dead430])

def pool925 : List FTab := [4032,266305,532610,1065279,2355720,4260927,16515072]

set_option maxHeartbeats 0 in
theorem dead925 : fits 6 pool925 = false :=
  replay_node (cs := [pool304,pool404,pool431]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead304, dead404, dead431])

def pool926 : List FTab := [4032,266305,532610,1065279,2355775,4260880,16515072]

set_option maxHeartbeats 0 in
theorem dead926 : fits 6 pool926 = false :=
  replay_node (cs := [pool302,pool304,pool405,pool432]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead302, dead304, dead405, dead432])

def pool927 : List FTab := [4032,266305,532671,1065220,2130440,4453392,16515135]

set_option maxHeartbeats 0 in
theorem dead927 : fits 6 pool927 = false :=
  replay_node (cs := [pool306,pool307,pool406,pool433]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead306, dead307, dead406, dead433])

def pool928 : List FTab := [4032,266305,532671,1065220,2130495,4453392,16515072]

set_option maxHeartbeats 0 in
theorem dead928 : fits 6 pool928 = false :=
  replay_node (cs := [pool306,pool407,pool434]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead306, dead407, dead434])

def pool929 : List FTab := [4032,266305,532671,1065220,2355720,4260880,16515135]

set_option maxHeartbeats 0 in
theorem dead929 : fits 6 pool929 = false :=
  replay_node (cs := [pool305,pool307,pool408,pool435]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead305, dead307, dead408, dead435])

def pool930 : List FTab := [4032,266305,532671,1065220,2355720,4260927,16515072]

set_option maxHeartbeats 0 in
theorem dead930 : fits 6 pool930 = false :=
  replay_node (cs := [pool305,pool409,pool436]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead305, dead409, dead436])

def pool931 : List FTab := [4032,266305,532671,1065279,2130440,4453392,16515072]

set_option maxHeartbeats 0 in
theorem dead931 : fits 6 pool931 = false :=
  replay_node (cs := [pool309,pool310,pool410,pool437]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead309, dead310, dead410, dead437])

def pool932 : List FTab := [4032,266305,532671,1065279,2355720,4260880,16515072]

set_option maxHeartbeats 0 in
theorem dead932 : fits 6 pool932 = false :=
  replay_node (cs := [pool308,pool310,pool411,pool438]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead308, dead310, dead411, dead438])

def pool933 : List FTab := [4032,266305,782466,1065220,2130495,4260927,16515072]

set_option maxHeartbeats 0 in
theorem dead933 : fits 6 pool933 = false :=
  replay_node (cs := [pool312,pool412,pool439]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead312, dead412, dead439])

def pool934 : List FTab := [4032,266305,782466,1065279,2130440,4260927,16515072]

set_option maxHeartbeats 0 in
theorem dead934 : fits 6 pool934 = false :=
  replay_node (cs := [pool311,pool413,pool440]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead311, dead413, dead440])

def pool935 : List FTab := [4032,266305,782466,1065279,2130495,4260880,16515072]

set_option maxHeartbeats 0 in
theorem dead935 : fits 6 pool935 = false :=
  replay_node (cs := [pool311,pool414,pool441]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead311, dead414, dead441])

def pool936 : List FTab := [4032,266305,782527,1065220,2130440,4260880,16515135]

set_option maxHeartbeats 0 in
theorem dead936 : fits 6 pool936 = false :=
  replay_node (cs := [pool313,pool315,pool415,pool442]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead313, dead315, dead415, dead442])

def pool937 : List FTab := [4032,266305,782527,1065279,2130440,4260880,16515072]

set_option maxHeartbeats 0 in
theorem dead937 : fits 6 pool937 = false :=
  replay_node (cs := [pool314,pool315,pool416,pool443]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead314, dead315, dead416, dead443])

def pool938 : List FTab := [4032,266367,532610,1065220,2130440,4453392,16515135]

set_option maxHeartbeats 0 in
theorem dead938 : fits 6 pool938 = false :=
  replay_node (cs := [pool318,pool320,pool417,pool444]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead318, dead320, dead417, dead444])

def pool939 : List FTab := [4032,266367,532610,1065220,2130440,4453439,16515072]

set_option maxHeartbeats 0 in
theorem dead939 : fits 6 pool939 = false :=
  replay_node (cs := [pool319,pool321,pool418,pool445]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead319, dead321, dead418, dead445])

def pool940 : List FTab := [4032,266367,532610,1065220,2130495,4453392,16515072]

set_option maxHeartbeats 0 in
theorem dead940 : fits 6 pool940 = false :=
  replay_node (cs := [pool318,pool321,pool419,pool446]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead318, dead321, dead419, dead446])

def pool941 : List FTab := [4032,266367,532610,1065220,2355720,4260880,16515135]

set_option maxHeartbeats 0 in
theorem dead941 : fits 6 pool941 = false :=
  replay_node (cs := [pool316,pool320,pool420,pool447]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead316, dead320, dead420, dead447])

def pool942 : List FTab := [4032,266367,532610,1065220,2355720,4260927,16515072]

set_option maxHeartbeats 0 in
theorem dead942 : fits 6 pool942 = false :=
  replay_node (cs := [pool316,pool321,pool421,pool448]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead316, dead321, dead421, dead448])

def pool943 : List FTab := [4032,266367,532610,1065220,2355775,4260880,16515072]

set_option maxHeartbeats 0 in
theorem dead943 : fits 6 pool943 = false :=
  replay_node (cs := [pool317,pool321,pool422,pool449]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead317, dead321, dead422, dead449])

def pool944 : List FTab := [4032,266367,532610,1065279,2130440,4453392,16515072]

set_option maxHeartbeats 0 in
theorem dead944 : fits 6 pool944 = false :=
  replay_node (cs := [pool323,pool324]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead323, dead324])

def pool945 : List FTab := [4032,266367,532610,1065279,2355720,4260880,16515072]

set_option maxHeartbeats 0 in
theorem dead945 : fits 6 pool945 = false :=
  replay_node (cs := [pool322,pool324]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead322, dead324])

def pool946 : List FTab := [4032,266367,532671,1065220,2130440,4453392,16515072]

set_option maxHeartbeats 0 in
theorem dead946 : fits 6 pool946 = false :=
  replay_node (cs := [pool326,pool327,pool423,pool450]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead326, dead327, dead423, dead450])

def pool947 : List FTab := [4032,266367,532671,1065220,2355720,4260880,16515072]

set_option maxHeartbeats 0 in
theorem dead947 : fits 6 pool947 = false :=
  replay_node (cs := [pool325,pool327,pool424,pool451]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead325, dead327, dead424, dead451])

def pool948 : List FTab := [4032,266367,782466,1065220,2130440,4260880,16515135]

set_option maxHeartbeats 0 in
theorem dead948 : fits 6 pool948 = false :=
  replay_node (cs := [pool328,pool331,pool425,pool452]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead328, dead331, dead425, dead452])

def pool949 : List FTab := [4032,266367,782466,1065220,2130440,4260927,16515072]

set_option maxHeartbeats 0 in
theorem dead949 : fits 6 pool949 = false :=
  replay_node (cs := [pool329,pool332,pool426,pool453]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead329, dead332, dead426, dead453])

def pool950 : List FTab := [4032,266367,782466,1065220,2130495,4260880,16515072]

set_option maxHeartbeats 0 in
theorem dead950 : fits 6 pool950 = false :=
  replay_node (cs := [pool329,pool333,pool427,pool454]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead329, dead333, dead427, dead454])

def pool951 : List FTab := [4032,266367,782466,1065279,2130440,4260880,16515072]

set_option maxHeartbeats 0 in
theorem dead951 : fits 6 pool951 = false :=
  replay_node (cs := [pool330,pool331]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead330, dead331])

def pool952 : List FTab := [4032,266367,782527,1065220,2130440,4260880,16515072]

set_option maxHeartbeats 0 in
theorem dead952 : fits 6 pool952 = false :=
  replay_node (cs := [pool334,pool335,pool428,pool455]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead334, dead335, dead428, dead455])

def pool953 : List FTab := [4095,258048,266305,532610,1065220,2130440,16581695]

set_option maxHeartbeats 0 in
theorem dead953 : fits 6 pool953 = false :=
  replay_node (cs := [pool336,pool342,pool383]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead336, dead342, dead383])

def pool954 : List FTab := [4095,258048,266305,532610,1065220,2130495,16581648]

set_option maxHeartbeats 0 in
theorem dead954 : fits 6 pool954 = false :=
  replay_node (cs := [pool336,pool343,pool384]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead336, dead343, dead384])

def pool955 : List FTab := [4095,258048,266305,532610,1065220,4260880,16548415]

set_option maxHeartbeats 0 in
theorem dead955 : fits 6 pool955 = false :=
  replay_node (cs := [pool336,pool344,pool385]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead336, dead344, dead385])

def pool956 : List FTab := [4095,258048,266305,532610,1065220,4260927,16548360]

set_option maxHeartbeats 0 in
theorem dead956 : fits 6 pool956 = false :=
  replay_node (cs := [pool336,pool345,pool386]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead336, dead345, dead386])

def pool957 : List FTab := [4095,258048,266305,532610,1065220,6391320,16515135]

set_option maxHeartbeats 0 in
theorem dead957 : fits 6 pool957 = false :=
  replay_node (cs := [pool336,pool346,pool351,pool387]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead336, dead346, dead351, dead387])

def pool958 : List FTab := [4095,258048,266305,532610,1065220,6391359,16515072]

set_option maxHeartbeats 0 in
theorem dead958 : fits 6 pool958 = false :=
  replay_node (cs := [pool336,pool337,pool347,pool352,pool364,pool388]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead336, dead337, dead347, dead352, dead364, dead388])

def pool959 : List FTab := [4095,258048,266305,532610,2130440,4260927,16531716]

set_option maxHeartbeats 0 in
theorem dead959 : fits 6 pool959 = false :=
  replay_node (cs := [pool337,pool353]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead337, dead353])

def pool960 : List FTab := [4095,258048,266305,532610,2130495,4260880,16531716]

set_option maxHeartbeats 0 in
theorem dead960 : fits 6 pool960 = false :=
  replay_node (cs := [pool337,pool354]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead337, dead354])

def pool961 : List FTab := [4095,258048,266305,532671,1065220,2130440,16581648]

set_option maxHeartbeats 0 in
theorem dead961 : fits 6 pool961 = false :=
  replay_node (cs := [pool338,pool348,pool389]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead338, dead348, dead389])

def pool962 : List FTab := [4095,258048,266305,532671,1065220,4260880,16548360]

set_option maxHeartbeats 0 in
theorem dead962 : fits 6 pool962 = false :=
  replay_node (cs := [pool338,pool349,pool390]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead338, dead349, dead390])

def pool963 : List FTab := [4095,258048,266305,532671,1065220,6391320,16515072]

set_option maxHeartbeats 0 in
theorem dead963 : fits 6 pool963 = false :=
  replay_node (cs := [pool338,pool339,pool350,pool355,pool367,pool391]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead338, dead339, dead350, dead355, dead367, dead391])

def pool964 : List FTab := [4095,258048,266305,532671,2130440,4260880,16531716]

set_option maxHeartbeats 0 in
theorem dead964 : fits 6 pool964 = false :=
  replay_node (cs := [pool339,pool356]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead339, dead356])

def pool965 : List FTab := [4095,258111,266305,532610,1065220,2130440,16581648]

set_option maxHeartbeats 0 in
theorem dead965 : fits 6 pool965 = false :=
  replay_node (cs := [pool340,pool343,pool399]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead340, dead343, dead399])

def pool966 : List FTab := [4095,258111,266305,532610,1065220,4260880,16548360]

set_option maxHeartbeats 0 in
theorem dead966 : fits 6 pool966 = false :=
  replay_node (cs := [pool340,pool345,pool400]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead340, dead345, dead400])

def pool967 : List FTab := [4095,258111,266305,532610,1065220,6391320,16515072]

set_option maxHeartbeats 0 in
theorem dead967 : fits 6 pool967 = false :=
  replay_node (cs := [pool340,pool341,pool347,pool355,pool393,pool401]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead340, dead341, dead347, dead355, dead393, dead401])

def pool968 : List FTab := [4095,258111,266305,532610,2130440,4260880,16531716]

set_option maxHeartbeats 0 in
theorem dead968 : fits 6 pool968 = false :=
  replay_node (cs := [pool341,pool356]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead341, dead356])

def pool969 : List FTab := [4095,266305,532610,1065220,2130440,4453392,16515135]

set_option maxHeartbeats 0 in
theorem dead969 : fits 6 pool969 = false :=
  replay_node (cs := [pool344,pool346,pool444]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead344, dead346, dead444])

def pool970 : List FTab := [4095,266305,532610,1065220,2130440,4453439,16515072]

set_option maxHeartbeats 0 in
theorem dead970 : fits 6 pool970 = false :=
  replay_node (cs := [pool345,pool347,pool402,pool445]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead345, dead347, dead402, dead445])

def pool971 : List FTab := [4095,266305,532610,1065220,2130495,4453392,16515072]

set_option maxHeartbeats 0 in
theorem dead971 : fits 6 pool971 = false :=
  replay_node (cs := [pool344,pool347,pool403,pool446]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead344, dead347, dead403, dead446])

def pool972 : List FTab := [4095,266305,532610,1065220,2355720,4260880,16515135]

set_option maxHeartbeats 0 in
theorem dead972 : fits 6 pool972 = false :=
  replay_node (cs := [pool342,pool346,pool447]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead342, dead346, dead447])

def pool973 : List FTab := [4095,266305,532610,1065220,2355720,4260927,16515072]

set_option maxHeartbeats 0 in
theorem dead973 : fits 6 pool973 = false :=
  replay_node (cs := [pool342,pool347,pool404,pool448]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead342, dead347, dead404, dead448])

def pool974 : List FTab := [4095,266305,532610,1065220,2355775,4260880,16515072]

set_option maxHeartbeats 0 in
theorem dead974 : fits 6 pool974 = false :=
  replay_node (cs := [pool343,pool347,pool405,pool449]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead343, dead347, dead405, dead449])

def pool975 : List FTab := [4095,266305,532671,1065220,2130440,4453392,16515072]

set_option maxHeartbeats 0 in
theorem dead975 : fits 6 pool975 = false :=
  replay_node (cs := [pool349,pool350,pool410,pool450]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead349, dead350, dead410, dead450])

def pool976 : List FTab := [4095,266305,532671,1065220,2355720,4260880,16515072]

set_option maxHeartbeats 0 in
theorem dead976 : fits 6 pool976 = false :=
  replay_node (cs := [pool348,pool350,pool411,pool451]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead348, dead350, dead411, dead451])

def pool977 : List FTab := [4095,266305,782466,1065220,2130440,4260880,16515135]

set_option maxHeartbeats 0 in
theorem dead977 : fits 6 pool977 = false :=
  replay_node (cs := [pool351,pool452]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead351, dead452])

def pool978 : List FTab := [4095,266305,782466,1065220,2130440,4260927,16515072]

set_option maxHeartbeats 0 in
theorem dead978 : fits 6 pool978 = false :=
  replay_node (cs := [pool352,pool353,pool413,pool453]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead352, dead353, dead413, dead453])

def pool979 : List FTab := [4095,266305,782466,1065220,2130495,4260880,16515072]

set_option maxHeartbeats 0 in
theorem dead979 : fits 6 pool979 = false :=
  replay_node (cs := [pool352,pool354,pool414,pool454]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead352, dead354, dead414, dead454])

def pool980 : List FTab := [4095,266305,782527,1065220,2130440,4260880,16515072]

set_option maxHeartbeats 0 in
theorem dead980 : fits 6 pool980 = false :=
  replay_node (cs := [pool355,pool356,pool416,pool455]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead355, dead356, dead416, dead455])

def pool981 : List FTab := [16447,258048,270273,532610,2130440,4260880,16515072]

set_option maxHeartbeats 0 in
theorem dead981 : fits 6 pool981 = false :=
  replay_node (cs := [pool357,pool358,pool359,pool360,pool361,pool362]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead357, dead358, dead359, dead360, dead361, dead362])

def pool982 : List FTab := [258048,266305,532610,1068996,2130495,4260927,16515072]

set_option maxHeartbeats 0 in
theorem dead982 : fits 6 pool982 = false :=
  replay_node (cs := [pool412]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead412])

def pool983 : List FTab := [258048,266305,532610,1069055,2130440,4260927,16515072]

set_option maxHeartbeats 0 in
theorem dead983 : fits 6 pool983 = false :=
  replay_node (cs := [pool364,pool402,pool404,pool413]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead364, dead402, dead404, dead413])

def pool984 : List FTab := [258048,266305,532610,1069055,2130495,4260880,16515072]

set_option maxHeartbeats 0 in
theorem dead984 : fits 6 pool984 = false :=
  replay_node (cs := [pool364,pool403,pool405,pool414]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead364, dead403, dead405, dead414])

def pool985 : List FTab := [258048,266305,532671,1068996,2130440,4260880,16515135]

set_option maxHeartbeats 0 in
theorem dead985 : fits 6 pool985 = false :=
  replay_node (cs := [pool365,pool406,pool408,pool415]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead365, dead406, dead408, dead415])

def pool986 : List FTab := [258048,266305,532671,1068996,2130440,4260927,16515072]

set_option maxHeartbeats 0 in
theorem dead986 : fits 6 pool986 = false :=
  replay_node (cs := [pool366,pool409]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead366, dead409])

def pool987 : List FTab := [258048,266305,532671,1068996,2130495,4260880,16515072]

set_option maxHeartbeats 0 in
theorem dead987 : fits 6 pool987 = false :=
  replay_node (cs := [pool366,pool407]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead366, dead407])

def pool988 : List FTab := [258048,266305,532671,1069055,2130440,4260880,16515072]

set_option maxHeartbeats 0 in
theorem dead988 : fits 6 pool988 = false :=
  replay_node (cs := [pool367,pool410,pool411,pool416]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead367, dead410, dead411, dead416])

def pool989 : List FTab := [258048,266367,532610,1068996,2130440,4260880,16515135]

set_option maxHeartbeats 0 in
theorem dead989 : fits 6 pool989 = false :=
  replay_node (cs := [pool368,pool417,pool420,pool425]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead368, dead417, dead420, dead425])

def pool990 : List FTab := [258048,266367,532610,1068996,2130440,4260927,16515072]

set_option maxHeartbeats 0 in
theorem dead990 : fits 6 pool990 = false :=
  replay_node (cs := [pool369,pool418,pool421,pool426]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead369, dead418, dead421, dead426])

def pool991 : List FTab := [258048,266367,532610,1068996,2130495,4260880,16515072]

set_option maxHeartbeats 0 in
theorem dead991 : fits 6 pool991 = false :=
  replay_node (cs := [pool369,pool419,pool422,pool427]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead369, dead419, dead422, dead427])

def pool992 : List FTab := [258048,266367,532671,1068996,2130440,4260880,16515072]

set_option maxHeartbeats 0 in
theorem dead992 : fits 6 pool992 = false :=
  replay_node (cs := [pool370,pool423,pool424,pool428]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead370, dead423, dead424, dead428])

def pool993 : List FTab := [258048,270273,532610,1065220,2130495,4260927,16515072]

set_option maxHeartbeats 0 in
theorem dead993 : fits 6 pool993 = false :=
  replay_node (cs := [pool439]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead439])

def pool994 : List FTab := [258048,270273,532610,1065279,2130440,4260927,16515072]

set_option maxHeartbeats 0 in
theorem dead994 : fits 6 pool994 = false :=
  replay_node (cs := [pool372,pool373,pool429,pool431,pool440]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead372, dead373, dead429, dead431, dead440])

def pool995 : List FTab := [258048,270273,532610,1065279,2130495,4260880,16515072]

set_option maxHeartbeats 0 in
theorem dead995 : fits 6 pool995 = false :=
  replay_node (cs := [pool371,pool373,pool430,pool432,pool441]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead371, dead373, dead430, dead432, dead441])

def pool996 : List FTab := [258048,270273,532671,1065220,2130440,4260880,16515135]

set_option maxHeartbeats 0 in
theorem dead996 : fits 6 pool996 = false :=
  replay_node (cs := [pool374,pool376,pool378,pool433,pool435,pool442]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead374, dead376, dead378, dead433, dead435, dead442])

def pool997 : List FTab := [258048,270273,532671,1065220,2130440,4260927,16515072]

set_option maxHeartbeats 0 in
theorem dead997 : fits 6 pool997 = false :=
  replay_node (cs := [pool374,pool377,pool379,pool436]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead374, dead377, dead379, dead436])

def pool998 : List FTab := [258048,270273,532671,1065220,2130495,4260880,16515072]

set_option maxHeartbeats 0 in
theorem dead998 : fits 6 pool998 = false :=
  replay_node (cs := [pool375,pool376,pool379,pool434]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead375, dead376, dead379, dead434])

def pool999 : List FTab := [258048,270273,532671,1065279,2130440,4260880,16515072]

set_option maxHeartbeats 0 in
theorem dead999 : fits 6 pool999 = false :=
  replay_node (cs := [pool380,pool381,pool382,pool437,pool438,pool443]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead380, dead381, dead382, dead437, dead438, dead443])

def pool1000 : List FTab := [258048,270335,532610,1065220,2130440,4260880,16515135]

set_option maxHeartbeats 0 in
theorem dead1000 : fits 6 pool1000 = false :=
  replay_node (cs := [pool383,pool385,pool387,pool444,pool447,pool452]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead383, dead385, dead387, dead444, dead447, dead452])

def pool1001 : List FTab := [258048,270335,532610,1065220,2130440,4260927,16515072]

set_option maxHeartbeats 0 in
theorem dead1001 : fits 6 pool1001 = false :=
  replay_node (cs := [pool383,pool386,pool388,pool445,pool448,pool453]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead383, dead386, dead388, dead445, dead448, dead453])

def pool1002 : List FTab := [258048,270335,532610,1065220,2130495,4260880,16515072]

set_option maxHeartbeats 0 in
theorem dead1002 : fits 6 pool1002 = false :=
  replay_node (cs := [pool384,pool385,pool388,pool446,pool449,pool454]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead384, dead385, dead388, dead446, dead449, dead454])

def pool1003 : List FTab := [258048,270335,532671,1065220,2130440,4260880,16515072]

set_option maxHeartbeats 0 in
theorem dead1003 : fits 6 pool1003 = false :=
  replay_node (cs := [pool389,pool390,pool391,pool450,pool451,pool455]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead389, dead390, dead391, dead450, dead451, dead455])

def pool1004 : List FTab := [258111,266305,532610,1068996,2130440,4260880,16515135]

set_option maxHeartbeats 0 in
theorem dead1004 : fits 6 pool1004 = false :=
  replay_node (cs := [pool392,pool415]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead392, dead415])

def pool1005 : List FTab := [258111,266305,532610,1069055,2130440,4260880,16515072]

set_option maxHeartbeats 0 in
theorem dead1005 : fits 6 pool1005 = false :=
  replay_node (cs := [pool393,pool402,pool405,pool416]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead393, dead402, dead405, dead416])

def pool1006 : List FTab := [258111,266367,532610,1068996,2130440,4260880,16515072]

set_option maxHeartbeats 0 in
theorem dead1006 : fits 6 pool1006 = false :=
  replay_node (cs := [pool394,pool418,pool422,pool428]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead394, dead418, dead422, dead428])

def pool1007 : List FTab := [258111,270273,532610,1065220,2130440,4260880,16515135]

set_option maxHeartbeats 0 in
theorem dead1007 : fits 6 pool1007 = false :=
  replay_node (cs := [pool395,pool442]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead395, dead442])

def pool1008 : List FTab := [258111,270273,532610,1065279,2130440,4260880,16515072]

set_option maxHeartbeats 0 in
theorem dead1008 : fits 6 pool1008 = false :=
  replay_node (cs := [pool396,pool397,pool398,pool429,pool432,pool443]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead396, dead397, dead398, dead429, dead432, dead443])

def pool1009 : List FTab := [258111,270335,532610,1065220,2130440,4260880,16515072]

set_option maxHeartbeats 0 in
theorem dead1009 : fits 6 pool1009 = false :=
  replay_node (cs := [pool399,pool400,pool401,pool445,pool449,pool455]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead399, dead400, dead401, dead445, dead449, dead455])

def pool1010 : List FTab := [0,63,4032,258048,266305,532610,1065220,16614936]

set_option maxHeartbeats 0 in
theorem dead1010 : fits 7 pool1010 = false :=
  replay_node (cs := [pool457]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead457])

def pool1011 : List FTab := [0,63,4032,258048,266305,532610,6391320,16531716]

set_option maxHeartbeats 0 in
theorem dead1011 : fits 7 pool1011 = false :=
  replay_node (cs := [pool456]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead456])

def pool1012 : List FTab := [0,63,4032,266305,532610,1065220,2355720,16581648]

set_option maxHeartbeats 0 in
theorem dead1012 : fits 7 pool1012 = false :=
  replay_node (cs := [pool460]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead460])

def pool1013 : List FTab := [0,63,4032,266305,532610,1065220,4453392,16548360]

set_option maxHeartbeats 0 in
theorem dead1013 : fits 7 pool1013 = false :=
  replay_node (cs := [pool461]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead461])

def pool1014 : List FTab := [0,63,4032,266305,532610,1065220,6551064,16515072]

set_option maxHeartbeats 0 in
theorem dead1014 : fits 7 pool1014 = false :=
  replay_node (cs := [pool458,pool462]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead458, dead462])

def pool1015 : List FTab := [0,63,4032,266305,782466,1065220,6391320,16515072]

set_option maxHeartbeats 0 in
theorem dead1015 : fits 7 pool1015 = false :=
  replay_node (cs := [pool456,pool459,pool463]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead456, dead459, dead463])

def pool1016 : List FTab := [0,63,4032,266305,782466,2130440,4260880,16531716]

set_option maxHeartbeats 0 in
theorem dead1016 : fits 7 pool1016 = false :=
  replay_node (cs := [pool456]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead456])

def pool1017 : List FTab := [0,63,258048,266305,532610,1068996,6391320,16515072]

set_option maxHeartbeats 0 in
theorem dead1017 : fits 7 pool1017 = false :=
  replay_node (cs := [pool458,pool459]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead458, dead459])

def pool1018 : List FTab := [0,63,258048,270273,532610,1065220,2130440,16581648]

set_option maxHeartbeats 0 in
theorem dead1018 : fits 7 pool1018 = false :=
  replay_node (cs := [pool457,pool460]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead457, dead460])

def pool1019 : List FTab := [0,63,258048,270273,532610,1065220,4260880,16548360]

set_option maxHeartbeats 0 in
theorem dead1019 : fits 7 pool1019 = false :=
  replay_node (cs := [pool457,pool461]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead457, dead461])

def pool1020 : List FTab := [0,63,258048,270273,532610,1065220,6391320,16515072]

set_option maxHeartbeats 0 in
theorem dead1020 : fits 7 pool1020 = false :=
  replay_node (cs := [pool457,pool462,pool463]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead457, dead462, dead463])

def pool1021 : List FTab := [0,63,266305,532610,1068996,2130440,4453392,16515072]

set_option maxHeartbeats 0 in
theorem dead1021 : fits 7 pool1021 = false :=
  replay_node (cs := [pool458]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead458])

def pool1022 : List FTab := [0,63,266305,532610,1068996,2355720,4260880,16515072]

set_option maxHeartbeats 0 in
theorem dead1022 : fits 7 pool1022 = false :=
  replay_node (cs := [pool458]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead458])

def pool1023 : List FTab := [0,63,266305,782466,1068996,2130440,4260880,16515072]

set_option maxHeartbeats 0 in
theorem dead1023 : fits 7 pool1023 = false :=
  replay_node (cs := [pool459]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead459])

def pool1024 : List FTab := [0,63,270273,532610,1065220,2130440,4453392,16515072]

set_option maxHeartbeats 0 in
theorem dead1024 : fits 7 pool1024 = false :=
  replay_node (cs := [pool461,pool462]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead461, dead462])

def pool1025 : List FTab := [0,63,270273,532610,1065220,2355720,4260880,16515072]

set_option maxHeartbeats 0 in
theorem dead1025 : fits 7 pool1025 = false :=
  replay_node (cs := [pool460,pool462]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead460, dead462])

def pool1026 : List FTab := [0,63,270273,782466,1065220,2130440,4260880,16515072]

set_option maxHeartbeats 0 in
theorem dead1026 : fits 7 pool1026 = false :=
  replay_node (cs := [pool463]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead463])

def pool1027 : List FTab := [63,512,4032,258048,266305,532610,1065220,16581648]

set_option maxHeartbeats 0 in
theorem dead1027 : fits 7 pool1027 = false :=
  replay_node (cs := [pool465,pool491,pool507,pool522,pool862]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead465, dead491, dead507, dead522, dead862])

def pool1028 : List FTab := [63,512,4032,258048,266305,532610,4260880,16531716]

set_option maxHeartbeats 0 in
theorem dead1028 : fits 7 pool1028 = false :=
  replay_node (cs := [pool464,pool498,pool508,pool523,pool863]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead464, dead498, dead508, dead523, dead863])

def pool1029 : List FTab := [63,512,4032,266305,532610,1065220,4453392,16515072]

set_option maxHeartbeats 0 in
theorem dead1029 : fits 7 pool1029 = false :=
  replay_node (cs := [pool466,pool468,pool535,pool539,pool564,pool864]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead466, dead468, dead535, dead539, dead564, dead864])

def pool1030 : List FTab := [63,512,4032,266305,782466,1065220,4260880,16515072]

set_option maxHeartbeats 0 in
theorem dead1030 : fits 7 pool1030 = false :=
  replay_node (cs := [pool464,pool467,pool469,pool569,pool570,pool603,pool865]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead464, dead467, dead469, dead569, dead570, dead603, dead865])

def pool1031 : List FTab := [63,512,258048,266305,532610,1068996,4260880,16515072]

set_option maxHeartbeats 0 in
theorem dead1031 : fits 7 pool1031 = false :=
  replay_node (cs := [pool466,pool467,pool643,pool657,pool721,pool866]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead466, dead467, dead643, dead657, dead721, dead866])

def pool1032 : List FTab := [63,512,258048,270273,532610,1065220,4260880,16515072]

set_option maxHeartbeats 0 in
theorem dead1032 : fits 7 pool1032 = false :=
  replay_node (cs := [pool465,pool468,pool469,pool669,pool673,pool709,pool722,pool867]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead465, dead468, dead469, dead669, dead673, dead709, dead722, dead867])

def pool1033 : List FTab := [63,1024,4032,258048,266305,532610,1065220,16548360]

set_option maxHeartbeats 0 in
theorem dead1033 : fits 7 pool1033 = false :=
  replay_node (cs := [pool471,pool490,pool509,pool524,pool868]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead471, dead490, dead509, dead524, dead868])

def pool1034 : List FTab := [63,1024,4032,258048,266305,532610,2130440,16531716]

set_option maxHeartbeats 0 in
theorem dead1034 : fits 7 pool1034 = false :=
  replay_node (cs := [pool470,pool497,pool510,pool525,pool869]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead470, dead497, dead510, dead525, dead869])

def pool1035 : List FTab := [63,1024,4032,266305,532610,1065220,2355720,16515072]

set_option maxHeartbeats 0 in
theorem dead1035 : fits 7 pool1035 = false :=
  replay_node (cs := [pool472,pool474,pool529,pool533,pool565,pool870]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead472, dead474, dead529, dead533, dead565, dead870])

def pool1036 : List FTab := [63,1024,4032,266305,782466,1065220,2130440,16515072]

set_option maxHeartbeats 0 in
theorem dead1036 : fits 7 pool1036 = false :=
  replay_node (cs := [pool470,pool473,pool475,pool566,pool567,pool604,pool871]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead470, dead473, dead475, dead566, dead567, dead604, dead871])

def pool1037 : List FTab := [63,1024,258048,266305,532610,1068996,2130440,16515072]

set_option maxHeartbeats 0 in
theorem dead1037 : fits 7 pool1037 = false :=
  replay_node (cs := [pool472,pool473,pool642,pool658,pool723,pool872]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead472, dead473, dead642, dead658, dead723, dead872])

def pool1038 : List FTab := [63,1024,258048,270273,532610,1065220,2130440,16515072]

set_option maxHeartbeats 0 in
theorem dead1038 : fits 7 pool1038 = false :=
  replay_node (cs := [pool471,pool474,pool475,pool662,pool666,pool710,pool724,pool873]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead471, dead474, dead475, dead662, dead666, dead710, dead724, dead873])

def pool1039 : List FTab := [63,1536,4032,258048,266305,532610,1065220,16515072]

set_option maxHeartbeats 0 in
theorem dead1039 : fits 7 pool1039 = false :=
  replay_node (cs := [pool476,pool477,pool478,pool479,pool489,pool511,pool526,pool874]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead476, dead477, dead478, dead479, dead489, dead511, dead526, dead874])

def pool1040 : List FTab := [63,4032,16384,258048,266305,532610,2130440,16581648]

set_option maxHeartbeats 0 in
theorem dead1040 : fits 7 pool1040 = false :=
  replay_node (cs := [pool481,pool482,pool517,pool627,pool633,pool875]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead481, dead482, dead517, dead627, dead633, dead875])

def pool1041 : List FTab := [63,4032,16384,258048,266305,532610,4260880,16548360]

set_option maxHeartbeats 0 in
theorem dead1041 : fits 7 pool1041 = false :=
  replay_node (cs := [pool481,pool483,pool518,pool628,pool634,pool876]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead481, dead483, dead518, dead628, dead634, dead876])

def pool1042 : List FTab := [63,4032,16384,258048,266305,532610,6391320,16515072]

set_option maxHeartbeats 0 in
theorem dead1042 : fits 7 pool1042 = false :=
  replay_node (cs := [pool481,pool484,pool485,pool499,pool519,pool629,pool635,pool877]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead481, dead484, dead485, dead499, dead519, dead629, dead635, dead877])

def pool1043 : List FTab := [63,4032,16384,266305,532610,2130440,4453392,16515072]

set_option maxHeartbeats 0 in
theorem dead1043 : fits 7 pool1043 = false :=
  replay_node (cs := [pool483,pool484,pool617,pool630,pool636,pool878]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead483, dead484, dead617, dead630, dead636, dead878])

def pool1044 : List FTab := [63,4032,16384,266305,532610,2355720,4260880,16515072]

set_option maxHeartbeats 0 in
theorem dead1044 : fits 7 pool1044 = false :=
  replay_node (cs := [pool482,pool484,pool618,pool631,pool637,pool879]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead482, dead484, dead618, dead631, dead637, dead879])

def pool1045 : List FTab := [63,4032,16384,266305,782466,2130440,4260880,16515072]

set_option maxHeartbeats 0 in
theorem dead1045 : fits 7 pool1045 = false :=
  replay_node (cs := [pool485,pool583,pool619,pool632,pool638,pool880]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead485, dead583, dead619, dead632, dead638, dead880])

def pool1046 : List FTab := [63,4032,20480,266305,532610,2130440,4260880,16515072]

set_option maxHeartbeats 0 in
theorem dead1046 : fits 7 pool1046 = false :=
  replay_node (cs := [pool486,pool487,pool488,pool639,pool881]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead486, dead487, dead488, dead639, dead881])

def pool1047 : List FTab := [63,4032,258048,266305,532610,1065220,2130440,16516096]

set_option maxHeartbeats 0 in
theorem dead1047 : fits 7 pool1047 = false :=
  replay_node (cs := [pool490,pool529,pool566,pool662]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead490, dead529, dead566, dead662])

def pool1048 : List FTab := [63,4032,258048,266305,532610,1065220,2130440,16581695]

set_option maxHeartbeats 0 in
theorem dead1048 : fits 7 pool1048 = false :=
  replay_node (cs := [pool493,pool530,pool663,pool886,pool898,pool953]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead493, dead530, dead663, dead886, dead898, dead953])

def pool1049 : List FTab := [63,4032,258048,266305,532610,1065220,2130440,16614936]

set_option maxHeartbeats 0 in
theorem dead1049 : fits 7 pool1049 = false :=
  replay_node (cs := [pool531,pool664]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead531, dead664])

def pool1050 : List FTab := [63,4032,258048,266305,532610,1065220,2130495,16581648]

set_option maxHeartbeats 0 in
theorem dead1050 : fits 7 pool1050 = false :=
  replay_node (cs := [pool493,pool532,pool665,pool882,pool887,pool899,pool954]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead493, dead532, dead665, dead882, dead887, dead899, dead954])

def pool1051 : List FTab := [63,4032,258048,266305,532610,1065220,2131464,16515072]

set_option maxHeartbeats 0 in
theorem dead1051 : fits 7 pool1051 = false :=
  replay_node (cs := [pool490,pool497,pool533,pool567,pool642,pool666]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead490, dead497, dead533, dead567, dead642, dead666])

def pool1052 : List FTab := [63,4032,258048,266305,532610,1065220,2355720,16581648]

set_option maxHeartbeats 0 in
theorem dead1052 : fits 7 pool1052 = false :=
  replay_node (cs := [pool482,pool667]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead482, dead667])

def pool1053 : List FTab := [63,4032,258048,266305,532610,1065220,2663050,16581648]

set_option maxHeartbeats 0 in
theorem dead1053 : fits 7 pool1053 = false :=
  replay_node (cs := [pool534,pool568,pool668]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead534, dead568, dead668])

def pool1054 : List FTab := [63,4032,258048,266305,532610,1065220,4260880,16515584]

set_option maxHeartbeats 0 in
theorem dead1054 : fits 7 pool1054 = false :=
  replay_node (cs := [pool491,pool535,pool569,pool669]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead491, dead535, dead569, dead669])

def pool1055 : List FTab := [63,4032,258048,266305,532610,1065220,4260880,16548415]

set_option maxHeartbeats 0 in
theorem dead1055 : fits 7 pool1055 = false :=
  replay_node (cs := [pool493,pool536,pool670,pool888,pool900,pool955]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead493, dead536, dead670, dead888, dead900, dead955])

def pool1056 : List FTab := [63,4032,258048,266305,532610,1065220,4260880,16614936]

set_option maxHeartbeats 0 in
theorem dead1056 : fits 7 pool1056 = false :=
  replay_node (cs := [pool537,pool671]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead537, dead671])

def pool1057 : List FTab := [63,4032,258048,266305,532610,1065220,4260927,16548360]

set_option maxHeartbeats 0 in
theorem dead1057 : fits 7 pool1057 = false :=
  replay_node (cs := [pool493,pool538,pool672,pool883,pool889,pool901,pool956]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead493, dead538, dead672, dead883, dead889, dead901, dead956])

def pool1058 : List FTab := [63,4032,258048,266305,532610,1065220,4261392,16515072]

set_option maxHeartbeats 0 in
theorem dead1058 : fits 7 pool1058 = false :=
  replay_node (cs := [pool491,pool498,pool539,pool570,pool643,pool673]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead491, dead498, dead539, dead570, dead643, dead673])

def pool1059 : List FTab := [63,4032,258048,266305,532610,1065220,4453392,16548360]

set_option maxHeartbeats 0 in
theorem dead1059 : fits 7 pool1059 = false :=
  replay_node (cs := [pool483,pool674]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead483, dead674])

def pool1060 : List FTab := [63,4032,258048,266305,532610,1065220,4793490,16548360]

set_option maxHeartbeats 0 in
theorem dead1060 : fits 7 pool1060 = false :=
  replay_node (cs := [pool540,pool571,pool675]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead540, dead571, dead675])

def pool1061 : List FTab := [63,4032,258048,266305,532610,1065220,6391320,16515135]

set_option maxHeartbeats 0 in
theorem dead1061 : fits 7 pool1061 = false :=
  replay_node (cs := [pool493,pool500,pool542,pool572,pool644,pool676,pool890,pool902,pool914,pool957]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead493, dead500, dead542, dead572, dead644, dead676, dead890, dead902, dead914, dead957])

def pool1062 : List FTab := [63,4032,258048,266305,532610,1065220,6391320,16531716]

set_option maxHeartbeats 0 in
theorem dead1062 : fits 7 pool1062 = false :=
  replay_node (cs := [pool543,pool573,pool645]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead543, dead573, dead645])

def pool1063 : List FTab := [63,4032,258048,266305,532610,1065220,6391320,16548360]

set_option maxHeartbeats 0 in
theorem dead1063 : fits 7 pool1063 = false :=
  replay_node (cs := [pool492,pool544,pool646,pool677]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead492, dead544, dead646, dead677])

def pool1064 : List FTab := [63,4032,258048,266305,532610,1065220,6391320,16581648]

set_option maxHeartbeats 0 in
theorem dead1064 : fits 7 pool1064 = false :=
  replay_node (cs := [pool492,pool545,pool647,pool678]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead492, dead545, dead647, dead678])

def pool1065 : List FTab := [63,4032,258048,266305,532610,1065220,6391320,16614936]

set_option maxHeartbeats 0 in
theorem dead1065 : fits 7 pool1065 = false :=
  replay_node (cs := [pool546,pool648,pool679]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead546, dead648, dead679])

def pool1066 : List FTab := [63,4032,258048,266305,532610,1065220,6391320,16648224]

set_option maxHeartbeats 0 in
theorem dead1066 : fits 7 pool1066 = false :=
  replay_node (cs := [pool547,pool649]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead547, dead649])

def pool1067 : List FTab := [63,4032,258048,266305,532610,1065220,6391359,16515072]

set_option maxHeartbeats 0 in
theorem dead1067 : fits 7 pool1067 = false :=
  replay_node (cs := [pool493,pool501,pool548,pool574,pool650,pool680,pool884,pool891,pool903,pool958]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead493, dead501, dead548, dead574, dead650, dead680, dead884, dead891, dead903, dead958])

def pool1068 : List FTab := [63,4032,258048,266305,532610,1065220,6551064,16515072]

set_option maxHeartbeats 0 in
theorem dead1068 : fits 7 pool1068 = false :=
  replay_node (cs := [pool484,pool502,pool575,pool651,pool681]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead484, dead502, dead575, dead651, dead681])

def pool1069 : List FTab := [63,4032,258048,266305,532610,1065220,6923930,16515072]

set_option maxHeartbeats 0 in
theorem dead1069 : fits 7 pool1069 = false :=
  replay_node (cs := [pool480,pool503,pool549,pool576,pool652,pool682]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead480, dead503, dead549, dead576, dead652, dead682])

def pool1070 : List FTab := [63,4032,258048,266305,532610,1065220,8521760,16614936]

set_option maxHeartbeats 0 in
theorem dead1070 : fits 7 pool1070 = false :=
  replay_node (cs := [pool550,pool683]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead550, dead683])

def pool1071 : List FTab := [63,4032,258048,266305,532610,1065220,16515072,16614936]

set_option maxHeartbeats 0 in
theorem dead1071 : fits 7 pool1071 = false :=
  replay_node (cs := [pool504,pool578,pool684]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead504, dead578, dead684])

def pool1072 : List FTab := [63,4032,258048,266305,532610,1065220,16548360,16581648]

set_option maxHeartbeats 0 in
theorem dead1072 : fits 7 pool1072 = false :=
  replay_node (cs := [pool492,pool579,pool685]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead492, dead579, dead685])

def pool1073 : List FTab := [63,4032,258048,266305,532610,1065220,16548360,16614936]

set_option maxHeartbeats 0 in
theorem dead1073 : fits 7 pool1073 = false :=
  replay_node (cs := [pool686]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead686])

def pool1074 : List FTab := [63,4032,258048,266305,532610,1065220,16581648,16614936]

set_option maxHeartbeats 0 in
theorem dead1074 : fits 7 pool1074 = false :=
  replay_node (cs := [pool687]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead687])

def pool1075 : List FTab := [63,4032,258048,266305,532610,1065220,16614936]

set_option maxHeartbeats 0 in
theorem dead1075 : fits 7 pool1075 = false :=
  replay_node (cs := [pool481,pool493,pool494,pool495,pool496,pool505,pool514,pool516,pool520,pool527,pool620,pool640,pool688]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead481, dead493, dead494, dead495, dead496, dead505, dead514, dead516, dead520, dead527, dead620, dead640, dead688])

def pool1076 : List FTab := [63,4032,258048,266305,532610,1065220,16614936,16777215]

set_option maxHeartbeats 0 in
theorem dead1076 : fits 7 pool1076 = false :=
  replay_node (cs := [pool689]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead689])

def pool1077 : List FTab := [63,4032,258048,266305,532610,1065279,2130440,16581648]

set_option maxHeartbeats 0 in
theorem dead1077 : fits 7 pool1077 = false :=
  replay_node (cs := [pool494,pool551,pool690,pool882,pool892,pool904,pool915]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead494, dead551, dead690, dead882, dead892, dead904, dead915])

def pool1078 : List FTab := [63,4032,258048,266305,532610,1065279,4260880,16548360]

set_option maxHeartbeats 0 in
theorem dead1078 : fits 7 pool1078 = false :=
  replay_node (cs := [pool494,pool552,pool691,pool883,pool893,pool905,pool916]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead494, dead552, dead691, dead883, dead893, dead905, dead916])

def pool1079 : List FTab := [63,4032,258048,266305,532610,1065279,6391320,16515072]

set_option maxHeartbeats 0 in
theorem dead1079 : fits 7 pool1079 = false :=
  replay_node (cs := [pool494,pool500,pool553,pool580,pool653,pool692,pool884,pool894,pool906,pool917]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead494, dead500, dead553, dead580, dead653, dead692, dead884, dead894, dead906, dead917])

def pool1080 : List FTab := [63,4032,258048,266305,532610,1068996,2130440,16581648]

set_option maxHeartbeats 0 in
theorem dead1080 : fits 7 pool1080 = false :=
  replay_node (cs := [pool495,pool554,pool693]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead495, dead554, dead693])

def pool1081 : List FTab := [63,4032,258048,266305,532610,1068996,4260880,16548360]

set_option maxHeartbeats 0 in
theorem dead1081 : fits 7 pool1081 = false :=
  replay_node (cs := [pool495,pool555,pool694]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead495, dead555, dead694])

def pool1082 : List FTab := [63,4032,258048,266305,532610,1068996,6391320,16515072]

set_option maxHeartbeats 0 in
theorem dead1082 : fits 7 pool1082 = false :=
  replay_node (cs := [pool478,pool495,pool556,pool581,pool695]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead478, dead495, dead556, dead581, dead695])

def pool1083 : List FTab := [63,4032,258048,266305,532610,1331525,2130440,16581648]

set_option maxHeartbeats 0 in
theorem dead1083 : fits 7 pool1083 = false :=
  replay_node (cs := [pool486,pool496,pool557,pool696]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead486, dead496, dead557, dead696])

def pool1084 : List FTab := [63,4032,258048,266305,532610,1331525,4260880,16548360]

set_option maxHeartbeats 0 in
theorem dead1084 : fits 7 pool1084 = false :=
  replay_node (cs := [pool487,pool496,pool558,pool697]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead487, dead496, dead558, dead697])

def pool1085 : List FTab := [63,4032,258048,266305,532610,1331525,6391320,16515072]

set_option maxHeartbeats 0 in
theorem dead1085 : fits 7 pool1085 = false :=
  replay_node (cs := [pool488,pool496,pool559,pool582,pool654,pool698]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead488, dead496, dead559, dead582, dead654, dead698])

def pool1086 : List FTab := [63,4032,258048,266305,532610,2130440,4260880,16531456]

set_option maxHeartbeats 0 in
theorem dead1086 : fits 7 pool1086 = false :=
  replay_node (cs := [pool499,pool583,pool702]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead499, dead583, dead702])

def pool1087 : List FTab := [63,4032,258048,266305,532610,2130440,4260880,16531775]

set_option maxHeartbeats 0 in
theorem dead1087 : fits 7 pool1087 = false :=
  replay_node (cs := [pool500,pool584,pool895,pool907,pool918]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead500, dead584, dead895, dead907, dead918])

def pool1088 : List FTab := [63,4032,258048,266305,532610,2130440,4260927,16531716]

set_option maxHeartbeats 0 in
theorem dead1088 : fits 7 pool1088 = false :=
  replay_node (cs := [pool501,pool585,pool885,pool896,pool908,pool959]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead501, dead585, dead885, dead896, dead908, dead959])

def pool1089 : List FTab := [63,4032,258048,266305,532610,2130440,4453392,16531716]

set_option maxHeartbeats 0 in
theorem dead1089 : fits 7 pool1089 = false :=
  replay_node (cs := [pool502,pool560,pool586]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead502, dead560, dead586])

def pool1090 : List FTab := [63,4032,258048,266305,532610,2130440,4793490,16531716]

set_option maxHeartbeats 0 in
theorem dead1090 : fits 7 pool1090 = false :=
  replay_node (cs := [pool503,pool513,pool587]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead503, dead513, dead587])

def pool1091 : List FTab := [63,4032,258048,266305,532610,2130440,6391320,16531716]

set_option maxHeartbeats 0 in
theorem dead1091 : fits 7 pool1091 = false :=
  replay_node (cs := [pool589]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead589])

def pool1092 : List FTab := [63,4032,258048,266305,532610,2130440,16531716,16581648]

set_option maxHeartbeats 0 in
theorem dead1092 : fits 7 pool1092 = false :=
  replay_node (cs := [pool504,pool590,pool703]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead504, dead590, dead703])

def pool1093 : List FTab := [63,4032,258048,266305,532610,2130495,4260880,16531716]

set_option maxHeartbeats 0 in
theorem dead1093 : fits 7 pool1093 = false :=
  replay_node (cs := [pool501,pool591,pool885,pool897,pool909,pool960]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead501, dead591, dead885, dead897, dead909, dead960])

def pool1094 : List FTab := [63,4032,258048,266305,532610,2355720,4260880,16531716]

set_option maxHeartbeats 0 in
theorem dead1094 : fits 7 pool1094 = false :=
  replay_node (cs := [pool502,pool560,pool592]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead502, dead560, dead592])

def pool1095 : List FTab := [63,4032,258048,266305,532610,2663050,4260880,16531716]

set_option maxHeartbeats 0 in
theorem dead1095 : fits 7 pool1095 = false :=
  replay_node (cs := [pool503,pool513,pool593]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead503, dead513, dead593])

def pool1096 : List FTab := [63,4032,258048,266305,532610,4260880,6391320,16531716]

set_option maxHeartbeats 0 in
theorem dead1096 : fits 7 pool1096 = false :=
  replay_node (cs := [pool595]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead595])

def pool1097 : List FTab := [63,4032,258048,266305,532610,4260880,16531716,16548360]

set_option maxHeartbeats 0 in
theorem dead1097 : fits 7 pool1097 = false :=
  replay_node (cs := [pool504,pool596,pool704]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead504, dead596, dead704])

def pool1098 : List FTab := [63,4032,258048,266305,532610,6391320,8521760,16531716]

set_option maxHeartbeats 0 in
theorem dead1098 : fits 7 pool1098 = false :=
  replay_node (cs := [pool597,pool655]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead597, dead655])

def pool1099 : List FTab := [63,4032,258048,266305,532610,6391320,16515072,16531716]

set_option maxHeartbeats 0 in
theorem dead1099 : fits 7 pool1099 = false :=
  replay_node (cs := [pool504,pool598,pool705]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead504, dead598, dead705])

def pool1100 : List FTab := [63,4032,258048,266305,532610,6391320,16531716]

set_option maxHeartbeats 0 in
theorem dead1100 : fits 7 pool1100 = false :=
  replay_node (cs := [pool476,pool500,pool501,pool502,pool503,pool506,pool512,pool515,pool521,pool528,pool599,pool621,pool641]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead476, dead500, dead501, dead502, dead503, dead506, dead512, dead515, dead521, dead528, dead599, dead621, dead641])

def pool1101 : List FTab := [63,4032,258048,266305,532610,6391320,16531716,16777215]

set_option maxHeartbeats 0 in
theorem dead1101 : fits 7 pool1101 = false :=
  replay_node (cs := [pool600]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead600])

def pool1102 : List FTab := [63,4032,258048,266305,532671,1065220,2130440,16581648]

set_option maxHeartbeats 0 in
theorem dead1102 : fits 7 pool1102 = false :=
  replay_node (cs := [pool505,pool561,pool706,pool886,pool887,pool892,pool910,pool961]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead505, dead561, dead706, dead886, dead887, dead892, dead910, dead961])

def pool1103 : List FTab := [63,4032,258048,266305,532671,1065220,4260880,16548360]

set_option maxHeartbeats 0 in
theorem dead1103 : fits 7 pool1103 = false :=
  replay_node (cs := [pool505,pool562,pool707,pool888,pool889,pool893,pool911,pool962]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead505, dead562, dead707, dead888, dead889, dead893, dead911, dead962])

def pool1104 : List FTab := [63,4032,258048,266305,532671,1065220,6391320,16515072]

set_option maxHeartbeats 0 in
theorem dead1104 : fits 7 pool1104 = false :=
  replay_node (cs := [pool505,pool506,pool563,pool601,pool656,pool708,pool890,pool891,pool894,pool912,pool963]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead505, dead506, dead563, dead601, dead656, dead708, dead890, dead891, dead894, dead912, dead963])

def pool1105 : List FTab := [63,4032,258048,266305,532671,2130440,4260880,16531716]

set_option maxHeartbeats 0 in
theorem dead1105 : fits 7 pool1105 = false :=
  replay_node (cs := [pool506,pool602,pool895,pool896,pool897,pool913,pool964]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead506, dead602, dead895, dead896, dead897, dead913, dead964])

def pool1106 : List FTab := [63,4032,258048,266305,533122,1065220,4260880,16515072]

set_option maxHeartbeats 0 in
theorem dead1106 : fits 7 pool1106 = false :=
  replay_node (cs := [pool507,pool508,pool564,pool603,pool657,pool709]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead507, dead508, dead564, dead603, dead657, dead709])

def pool1107 : List FTab := [63,4032,258048,266305,533634,1065220,2130440,16515072]

set_option maxHeartbeats 0 in
theorem dead1107 : fits 7 pool1107 = false :=
  replay_node (cs := [pool509,pool510,pool565,pool604,pool658,pool710]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead509, dead510, dead565, dead604, dead658, dead710])

def pool1108 : List FTab := [63,4032,258048,266305,782466,1065220,6391320,16515072]

set_option maxHeartbeats 0 in
theorem dead1108 : fits 7 pool1108 = false :=
  replay_node (cs := [pool485,pool512,pool575,pool659,pool711]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead485, dead512, dead575, dead659, dead711])

def pool1109 : List FTab := [63,4032,258048,266305,782466,2130440,4260880,16531716]

set_option maxHeartbeats 0 in
theorem dead1109 : fits 7 pool1109 = false :=
  replay_node (cs := [pool512,pool586,pool592]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead512, dead586, dead592])

def pool1110 : List FTab := [63,4032,258048,266305,1065220,2663050,4793490,16515072]

set_option maxHeartbeats 0 in
theorem dead1110 : fits 7 pool1110 = false :=
  replay_node (cs := [pool513,pool605,pool606,pool660,pool712]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead513, dead605, dead606, dead660, dead712])

def pool1111 : List FTab := [63,4032,258048,266367,532610,1065220,2130440,16581648]

set_option maxHeartbeats 0 in
theorem dead1111 : fits 7 pool1111 = false :=
  replay_node (cs := [pool514,pool608,pool713,pool898,pool899,pool904,pool910,pool919]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead514, dead608, dead713, dead898, dead899, dead904, dead910, dead919])

def pool1112 : List FTab := [63,4032,258048,266367,532610,1065220,4260880,16548360]

set_option maxHeartbeats 0 in
theorem dead1112 : fits 7 pool1112 = false :=
  replay_node (cs := [pool514,pool609,pool714,pool900,pool901,pool905,pool911,pool920]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead514, dead609, dead714, dead900, dead901, dead905, dead911, dead920])

def pool1113 : List FTab := [63,4032,258048,266367,532610,1065220,6391320,16515072]

set_option maxHeartbeats 0 in
theorem dead1113 : fits 7 pool1113 = false :=
  replay_node (cs := [pool514,pool515,pool610,pool611,pool661,pool715,pool902,pool903,pool906,pool912,pool921]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead514, dead515, dead610, dead611, dead661, dead715, dead902, dead903, dead906, dead912, dead921])

def pool1114 : List FTab := [63,4032,258048,266367,532610,2130440,4260880,16531716]

set_option maxHeartbeats 0 in
theorem dead1114 : fits 7 pool1114 = false :=
  replay_node (cs := [pool515,pool612,pool907,pool908,pool909,pool913,pool922]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead515, dead612, dead907, dead908, dead909, dead913, dead922])

def pool1115 : List FTab := [63,4032,258048,270273,532610,1065220,2130440,16581648]

set_option maxHeartbeats 0 in
theorem dead1115 : fits 7 pool1115 = false :=
  replay_node (cs := [pool465,pool516,pool613,pool693]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead465, dead516, dead613, dead693])

def pool1116 : List FTab := [63,4032,258048,270273,532610,1065220,4260880,16548360]

set_option maxHeartbeats 0 in
theorem dead1116 : fits 7 pool1116 = false :=
  replay_node (cs := [pool471,pool516,pool614,pool694]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead471, dead516, dead614, dead694])

def pool1117 : List FTab := [63,4032,258048,270273,532610,1065220,6391320,16515072]

set_option maxHeartbeats 0 in
theorem dead1117 : fits 7 pool1117 = false :=
  replay_node (cs := [pool479,pool516,pool615,pool616,pool695]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead479, dead516, dead615, dead616, dead695])

def pool1118 : List FTab := [63,4032,258048,282689,532610,2130440,4260880,16515072]

set_option maxHeartbeats 0 in
theorem dead1118 : fits 7 pool1118 = false :=
  replay_node (cs := [pool517,pool518,pool519,pool617,pool618,pool619,pool716]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead517, dead518, dead519, dead617, dead618, dead619, dead716])

def pool1119 : List FTab := [63,4032,258111,266305,532610,1065220,2130440,16581648]

set_option maxHeartbeats 0 in
theorem dead1119 : fits 7 pool1119 = false :=
  replay_node (cs := [pool520,pool532,pool718,pool915,pool919,pool965]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead520, dead532, dead718, dead915, dead919, dead965])

def pool1120 : List FTab := [63,4032,258111,266305,532610,1065220,4260880,16548360]

set_option maxHeartbeats 0 in
theorem dead1120 : fits 7 pool1120 = false :=
  replay_node (cs := [pool520,pool538,pool719,pool916,pool920,pool966]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead520, dead538, dead719, dead916, dead920, dead966])

def pool1121 : List FTab := [63,4032,258111,266305,532610,1065220,6391320,16515072]

set_option maxHeartbeats 0 in
theorem dead1121 : fits 7 pool1121 = false :=
  replay_node (cs := [pool520,pool521,pool548,pool601,pool717,pool720,pool914,pool917,pool921,pool967]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead520, dead521, dead548, dead601, dead717, dead720, dead914, dead917, dead921, dead967])

def pool1122 : List FTab := [63,4032,258111,266305,532610,2130440,4260880,16531716]

set_option maxHeartbeats 0 in
theorem dead1122 : fits 7 pool1122 = false :=
  replay_node (cs := [pool521,pool602,pool918,pool922,pool968]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead521, dead602, dead918, dead922, dead968])

def pool1123 : List FTab := [63,4032,258560,266305,532610,1065220,4260880,16515072]

set_option maxHeartbeats 0 in
theorem dead1123 : fits 7 pool1123 = false :=
  replay_node (cs := [pool522,pool523,pool539,pool603,pool721,pool722]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead522, dead523, dead539, dead603, dead721, dead722])

def pool1124 : List FTab := [63,4032,259072,266305,532610,1065220,2130440,16515072]

set_option maxHeartbeats 0 in
theorem dead1124 : fits 7 pool1124 = false :=
  replay_node (cs := [pool524,pool525,pool533,pool604,pool723,pool724]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead524, dead525, dead533, dead604, dead723, dead724])

def pool1125 : List FTab := [63,4032,266305,532610,782466,1065220,2130440,16581648]

set_option maxHeartbeats 0 in
theorem dead1125 : fits 7 pool1125 = false :=
  replay_node (cs := [pool527,pool534,pool568,pool789]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead527, dead534, dead568, dead789])

def pool1126 : List FTab := [63,4032,266305,532610,782466,1065220,4260880,16548360]

set_option maxHeartbeats 0 in
theorem dead1126 : fits 7 pool1126 = false :=
  replay_node (cs := [pool527,pool540,pool571,pool790]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead527, dead540, dead571, dead790])

def pool1127 : List FTab := [63,4032,266305,532610,782466,1065220,6391320,16515072]

set_option maxHeartbeats 0 in
theorem dead1127 : fits 7 pool1127 = false :=
  replay_node (cs := [pool527,pool528,pool549,pool576,pool730,pool791]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead527, dead528, dead549, dead576, dead730, dead791])

def pool1128 : List FTab := [63,4032,266305,532610,782466,2130440,4260880,16531716]

set_option maxHeartbeats 0 in
theorem dead1128 : fits 7 pool1128 = false :=
  replay_node (cs := [pool528,pool587,pool593]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead528, dead587, dead593])

def pool1129 : List FTab := [63,4032,266305,532610,1065220,2130440,2355720,16581648]

set_option maxHeartbeats 0 in
theorem dead1129 : fits 7 pool1129 = false :=
  replay_node (cs := [pool531,pool792]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead531, dead792])

def pool1130 : List FTab := [63,4032,266305,532610,1065220,2130440,4453392,16515135]

set_option maxHeartbeats 0 in
theorem dead1130 : fits 7 pool1130 = false :=
  replay_node (cs := [pool536,pool542,pool732,pool793,pool927,pool938,pool969]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead536, dead542, dead732, dead793, dead927, dead938, dead969])

def pool1131 : List FTab := [63,4032,266305,532610,1065220,2130440,4453392,16531716]

set_option maxHeartbeats 0 in
theorem dead1131 : fits 7 pool1131 = false :=
  replay_node (cs := [pool543,pool733]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead543, dead733])

def pool1132 : List FTab := [63,4032,266305,532610,1065220,2130440,4453392,16548360]

set_option maxHeartbeats 0 in
theorem dead1132 : fits 7 pool1132 = false :=
  replay_node (cs := [pool544,pool734,pool794]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead544, dead734, dead794])

def pool1133 : List FTab := [63,4032,266305,532610,1065220,2130440,4453392,16581648]

set_option maxHeartbeats 0 in
theorem dead1133 : fits 7 pool1133 = false :=
  replay_node (cs := [pool537,pool545,pool735,pool795]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead537, dead545, dead735, dead795])

def pool1134 : List FTab := [63,4032,266305,532610,1065220,2130440,4453392,16648224]

set_option maxHeartbeats 0 in
theorem dead1134 : fits 7 pool1134 = false :=
  replay_node (cs := [pool547,pool736]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead547, dead736])

def pool1135 : List FTab := [63,4032,266305,532610,1065220,2130440,4453439,16515072]

set_option maxHeartbeats 0 in
theorem dead1135 : fits 7 pool1135 = false :=
  replay_node (cs := [pool538,pool548,pool737,pool796,pool923,pool939,pool970]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead538, dead548, dead737, dead796, dead923, dead939, dead970])

def pool1136 : List FTab := [63,4032,266305,532610,1065220,2130440,4977810,16515072]

set_option maxHeartbeats 0 in
theorem dead1136 : fits 7 pool1136 = false :=
  replay_node (cs := [pool540,pool549,pool605,pool738,pool797]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead540, dead549, dead605, dead738, dead797])

def pool1137 : List FTab := [63,4032,266305,532610,1065220,2130440,6551064,16515072]

set_option maxHeartbeats 0 in
theorem dead1137 : fits 7 pool1137 = false :=
  replay_node (cs := [pool544,pool739,pool798]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead544, dead739, dead798])

def pool1138 : List FTab := [63,4032,266305,532610,1065220,2130440,8648736,16581648]

set_option maxHeartbeats 0 in
theorem dead1138 : fits 7 pool1138 = false :=
  replay_node (cs := [pool550]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead550])

def pool1139 : List FTab := [63,4032,266305,532610,1065220,2130495,4453392,16515072]

set_option maxHeartbeats 0 in
theorem dead1139 : fits 7 pool1139 = false :=
  replay_node (cs := [pool536,pool548,pool740,pool799,pool924,pool928,pool940,pool971]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead536, dead548, dead740, dead799, dead924, dead928, dead940, dead971])

def pool1140 : List FTab := [63,4032,266305,532610,1065220,2355720,4260880,16515135]

set_option maxHeartbeats 0 in
theorem dead1140 : fits 7 pool1140 = false :=
  replay_node (cs := [pool530,pool542,pool741,pool800,pool929,pool941,pool972]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead530, dead542, dead741, dead800, dead929, dead941, dead972])

def pool1141 : List FTab := [63,4032,266305,532610,1065220,2355720,4260880,16531716]

set_option maxHeartbeats 0 in
theorem dead1141 : fits 7 pool1141 = false :=
  replay_node (cs := [pool543,pool742]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead543, dead742])

def pool1142 : List FTab := [63,4032,266305,532610,1065220,2355720,4260880,16548360]

set_option maxHeartbeats 0 in
theorem dead1142 : fits 7 pool1142 = false :=
  replay_node (cs := [pool531,pool544,pool743,pool801]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead531, dead544, dead743, dead801])

def pool1143 : List FTab := [63,4032,266305,532610,1065220,2355720,4260880,16581648]

set_option maxHeartbeats 0 in
theorem dead1143 : fits 7 pool1143 = false :=
  replay_node (cs := [pool545,pool744,pool802]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead545, dead744, dead802])

def pool1144 : List FTab := [63,4032,266305,532610,1065220,2355720,4260880,16648224]

set_option maxHeartbeats 0 in
theorem dead1144 : fits 7 pool1144 = false :=
  replay_node (cs := [pool547,pool745]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead547, dead745])

def pool1145 : List FTab := [63,4032,266305,532610,1065220,2355720,4260927,16515072]

set_option maxHeartbeats 0 in
theorem dead1145 : fits 7 pool1145 = false :=
  replay_node (cs := [pool530,pool548,pool746,pool803,pool925,pool930,pool942,pool973]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead530, dead548, dead746, dead803, dead925, dead930, dead942, dead973])

def pool1146 : List FTab := [63,4032,266305,532610,1065220,2355720,4453392,16515072]

set_option maxHeartbeats 0 in
theorem dead1146 : fits 7 pool1146 = false :=
  replay_node (cs := [pool541,pool560,pool747,pool804]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead541, dead560, dead747, dead804])

def pool1147 : List FTab := [63,4032,266305,532610,1065220,2355720,4793490,16515072]

set_option maxHeartbeats 0 in
theorem dead1147 : fits 7 pool1147 = false :=
  replay_node (cs := [pool549,pool606,pool748,pool805]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead549, dead606, dead748, dead805])

def pool1148 : List FTab := [63,4032,266305,532610,1065220,2355720,6391320,16515072]

set_option maxHeartbeats 0 in
theorem dead1148 : fits 7 pool1148 = false :=
  replay_node (cs := [pool531,pool541,pool749,pool806]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead531, dead541, dead749, dead806])

def pool1149 : List FTab := [63,4032,266305,532610,1065220,2355720,6551064,16515072]

set_option maxHeartbeats 0 in
theorem dead1149 : fits 7 pool1149 = false :=
  replay_node (cs := [pool484,pool750,pool807]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead484, dead750, dead807])

def pool1150 : List FTab := [63,4032,266305,532610,1065220,2355720,8521760,16581648]

set_option maxHeartbeats 0 in
theorem dead1150 : fits 7 pool1150 = false :=
  replay_node (cs := [pool808]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead808])

def pool1151 : List FTab := [63,4032,266305,532610,1065220,2355720,16515072,16581648]

set_option maxHeartbeats 0 in
theorem dead1151 : fits 7 pool1151 = false :=
  replay_node (cs := [pool809]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead809])

def pool1152 : List FTab := [63,4032,266305,532610,1065220,2355720,16581648]

set_option maxHeartbeats 0 in
theorem dead1152 : fits 7 pool1152 = false :=
  replay_node (cs := [pool482,pool530,pool532,pool534,pool551,pool554,pool557,pool561,pool608,pool613,pool622,pool725,pool810]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead482, dead530, dead532, dead534, dead551, dead554, dead557, dead561, dead608, dead613, dead622, dead725, dead810])

def pool1153 : List FTab := [63,4032,266305,532610,1065220,2355720,16581648,16777215]

set_option maxHeartbeats 0 in
theorem dead1153 : fits 7 pool1153 = false :=
  replay_node (cs := [pool811]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead811])

def pool1154 : List FTab := [63,4032,266305,532610,1065220,2355775,4260880,16515072]

set_option maxHeartbeats 0 in
theorem dead1154 : fits 7 pool1154 = false :=
  replay_node (cs := [pool532,pool548,pool751,pool812,pool926,pool943,pool974]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead532, dead548, dead751, dead812, dead926, dead943, dead974])

def pool1155 : List FTab := [63,4032,266305,532610,1065220,2663050,4453392,16515072]

set_option maxHeartbeats 0 in
theorem dead1155 : fits 7 pool1155 = false :=
  replay_node (cs := [pool549,pool605,pool752,pool813]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead549, dead605, dead752, dead813])

def pool1156 : List FTab := [63,4032,266305,532610,1065220,2880138,4260880,16515072]

set_option maxHeartbeats 0 in
theorem dead1156 : fits 7 pool1156 = false :=
  replay_node (cs := [pool534,pool549,pool606,pool753,pool814]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead534, dead549, dead606, dead753, dead814])

def pool1157 : List FTab := [63,4032,266305,532610,1065220,4260880,4453392,16548360]

set_option maxHeartbeats 0 in
theorem dead1157 : fits 7 pool1157 = false :=
  replay_node (cs := [pool537,pool815]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead537, dead815])

def pool1158 : List FTab := [63,4032,266305,532610,1065220,4260880,6551064,16515072]

set_option maxHeartbeats 0 in
theorem dead1158 : fits 7 pool1158 = false :=
  replay_node (cs := [pool545,pool754,pool816]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead545, dead754, dead816])

def pool1159 : List FTab := [63,4032,266305,532610,1065220,4260880,8648736,16548360]

set_option maxHeartbeats 0 in
theorem dead1159 : fits 7 pool1159 = false :=
  replay_node (cs := [pool550]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead550])

def pool1160 : List FTab := [63,4032,266305,532610,1065220,4453392,6391320,16515072]

set_option maxHeartbeats 0 in
theorem dead1160 : fits 7 pool1160 = false :=
  replay_node (cs := [pool537,pool541,pool755,pool817]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead537, dead541, dead755, dead817])

def pool1161 : List FTab := [63,4032,266305,532610,1065220,4453392,6551064,16515072]

set_option maxHeartbeats 0 in
theorem dead1161 : fits 7 pool1161 = false :=
  replay_node (cs := [pool484,pool756,pool818]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead484, dead756, dead818])

def pool1162 : List FTab := [63,4032,266305,532610,1065220,4453392,8521760,16548360]

set_option maxHeartbeats 0 in
theorem dead1162 : fits 7 pool1162 = false :=
  replay_node (cs := [pool819]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead819])

def pool1163 : List FTab := [63,4032,266305,532610,1065220,4453392,16515072,16548360]

set_option maxHeartbeats 0 in
theorem dead1163 : fits 7 pool1163 = false :=
  replay_node (cs := [pool820]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead820])

def pool1164 : List FTab := [63,4032,266305,532610,1065220,4453392,16548360]

set_option maxHeartbeats 0 in
theorem dead1164 : fits 7 pool1164 = false :=
  replay_node (cs := [pool483,pool536,pool538,pool540,pool552,pool555,pool558,pool562,pool609,pool614,pool623,pool726,pool821]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead483, dead536, dead538, dead540, dead552, dead555, dead558, dead562, dead609, dead614, dead623, dead726, dead821])

def pool1165 : List FTab := [63,4032,266305,532610,1065220,4453392,16548360,16777215]

set_option maxHeartbeats 0 in
theorem dead1165 : fits 7 pool1165 = false :=
  replay_node (cs := [pool822]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead822])

def pool1166 : List FTab := [63,4032,266305,532610,1065220,6391320,6551064,16515072]

set_option maxHeartbeats 0 in
theorem dead1166 : fits 7 pool1166 = false :=
  replay_node (cs := [pool546,pool757,pool823]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead546, dead757, dead823])

def pool1167 : List FTab := [63,4032,266305,532610,1065220,6391320,8648736,16515072]

set_option maxHeartbeats 0 in
theorem dead1167 : fits 7 pool1167 = false :=
  replay_node (cs := [pool550]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead550])

def pool1168 : List FTab := [63,4032,266305,532610,1065220,6551064,8521760,16515072]

set_option maxHeartbeats 0 in
theorem dead1168 : fits 7 pool1168 = false :=
  replay_node (cs := [pool547,pool758,pool824]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead547, dead758, dead824])

def pool1169 : List FTab := [63,4032,266305,532610,1065220,6551064,16515072]

set_option maxHeartbeats 0 in
theorem dead1169 : fits 7 pool1169 = false :=
  replay_node (cs := [pool484,pool542,pool543,pool548,pool549,pool553,pool556,pool559,pool563,pool610,pool615,pool624,pool727,pool731,pool759,pool825]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead484, dead542, dead543, dead548, dead549, dead553, dead556, dead559, dead563, dead610, dead615, dead624, dead727, dead731, dead759, dead825])

def pool1170 : List FTab := [63,4032,266305,532610,1065220,6551064,16515072,16777215]

set_option maxHeartbeats 0 in
theorem dead1170 : fits 7 pool1170 = false :=
  replay_node (cs := [pool760,pool826]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead760, dead826])

def pool1171 : List FTab := [63,4032,266305,532610,1065279,2130440,4453392,16515072]

set_option maxHeartbeats 0 in
theorem dead1171 : fits 7 pool1171 = false :=
  replay_node (cs := [pool552,pool553,pool761,pool827,pool923,pool924,pool931,pool944]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead552, dead553, dead761, dead827, dead923, dead924, dead931, dead944])

def pool1172 : List FTab := [63,4032,266305,532610,1065279,2355720,4260880,16515072]

set_option maxHeartbeats 0 in
theorem dead1172 : fits 7 pool1172 = false :=
  replay_node (cs := [pool551,pool553,pool762,pool828,pool925,pool926,pool932,pool945]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead551, dead553, dead762, dead828, dead925, dead926, dead932, dead945])

def pool1173 : List FTab := [63,4032,266305,532610,1068996,2130440,4453392,16515072]

set_option maxHeartbeats 0 in
theorem dead1173 : fits 7 pool1173 = false :=
  replay_node (cs := [pool466,pool555,pool556,pool829]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead466, dead555, dead556, dead829])

def pool1174 : List FTab := [63,4032,266305,532610,1068996,2355720,4260880,16515072]

set_option maxHeartbeats 0 in
theorem dead1174 : fits 7 pool1174 = false :=
  replay_node (cs := [pool472,pool554,pool556,pool830]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead472, dead554, dead556, dead830])

def pool1175 : List FTab := [63,4032,266305,532610,1331525,2130440,4453392,16515072]

set_option maxHeartbeats 0 in
theorem dead1175 : fits 7 pool1175 = false :=
  replay_node (cs := [pool558,pool559,pool763,pool831]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead558, dead559, dead763, dead831])

def pool1176 : List FTab := [63,4032,266305,532610,1331525,2355720,4260880,16515072]

set_option maxHeartbeats 0 in
theorem dead1176 : fits 7 pool1176 = false :=
  replay_node (cs := [pool557,pool559,pool764,pool832]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead557, dead559, dead764, dead832])

def pool1177 : List FTab := [63,4032,266305,532671,1065220,2130440,4453392,16515072]

set_option maxHeartbeats 0 in
theorem dead1177 : fits 7 pool1177 = false :=
  replay_node (cs := [pool562,pool563,pool765,pool835,pool927,pool928,pool931,pool946,pool975]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead562, dead563, dead765, dead835, dead927, dead928, dead931, dead946, dead975])

def pool1178 : List FTab := [63,4032,266305,532671,1065220,2355720,4260880,16515072]

set_option maxHeartbeats 0 in
theorem dead1178 : fits 7 pool1178 = false :=
  replay_node (cs := [pool561,pool563,pool766,pool836,pool929,pool930,pool932,pool947,pool976]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead561, dead563, dead766, dead836, dead929, dead930, dead932, dead947, dead976])

def pool1179 : List FTab := [63,4032,266305,782466,1065220,2130440,4260880,16515135]

set_option maxHeartbeats 0 in
theorem dead1179 : fits 7 pool1179 = false :=
  replay_node (cs := [pool572,pool584,pool768,pool837,pool936,pool948,pool977]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead572, dead584, dead768, dead837, dead936, dead948, dead977])

def pool1180 : List FTab := [63,4032,266305,782466,1065220,2130440,4260880,16531716]

set_option maxHeartbeats 0 in
theorem dead1180 : fits 7 pool1180 = false :=
  replay_node (cs := [pool573,pool769]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead573, dead769])

def pool1181 : List FTab := [63,4032,266305,782466,1065220,2130440,4260927,16515072]

set_option maxHeartbeats 0 in
theorem dead1181 : fits 7 pool1181 = false :=
  replay_node (cs := [pool574,pool585,pool770,pool838,pool933,pool934,pool949,pool978]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead574, dead585, dead770, dead838, dead933, dead934, dead949, dead978])

def pool1182 : List FTab := [63,4032,266305,782466,1065220,2130440,4453392,16515072]

set_option maxHeartbeats 0 in
theorem dead1182 : fits 7 pool1182 = false :=
  replay_node (cs := [pool575,pool586,pool771,pool839]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead575, dead586, dead771, dead839])

def pool1183 : List FTab := [63,4032,266305,782466,1065220,2130440,4793490,16515072]

set_option maxHeartbeats 0 in
theorem dead1183 : fits 7 pool1183 = false :=
  replay_node (cs := [pool571,pool576,pool587,pool606,pool772,pool840]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead571, dead576, dead587, dead606, dead772, dead840])

def pool1184 : List FTab := [63,4032,266305,782466,1065220,2130440,4977810,16515072]

set_option maxHeartbeats 0 in
theorem dead1184 : fits 7 pool1184 = false :=
  replay_node (cs := [pool577,pool588,pool607,pool773,pool841]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead577, dead588, dead607, dead773, dead841])

def pool1185 : List FTab := [63,4032,266305,782466,1065220,2130440,6391320,16515072]

set_option maxHeartbeats 0 in
theorem dead1185 : fits 7 pool1185 = false :=
  replay_node (cs := [pool589,pool774,pool842]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead589, dead774, dead842])

def pool1186 : List FTab := [63,4032,266305,782466,1065220,2130440,16515072,16581648]

set_option maxHeartbeats 0 in
theorem dead1186 : fits 7 pool1186 = false :=
  replay_node (cs := [pool578,pool579,pool590,pool843]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead578, dead579, dead590, dead843])

def pool1187 : List FTab := [63,4032,266305,782466,1065220,2130495,4260880,16515072]

set_option maxHeartbeats 0 in
theorem dead1187 : fits 7 pool1187 = false :=
  replay_node (cs := [pool574,pool591,pool775,pool844,pool933,pool935,pool950,pool979]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead574, dead591, dead775, dead844, dead933, dead935, dead950, dead979])

def pool1188 : List FTab := [63,4032,266305,782466,1065220,2355720,4260880,16515072]

set_option maxHeartbeats 0 in
theorem dead1188 : fits 7 pool1188 = false :=
  replay_node (cs := [pool575,pool592,pool776,pool845]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead575, dead592, dead776, dead845])

def pool1189 : List FTab := [63,4032,266305,782466,1065220,2663050,4260880,16515072]

set_option maxHeartbeats 0 in
theorem dead1189 : fits 7 pool1189 = false :=
  replay_node (cs := [pool568,pool576,pool593,pool605,pool777,pool846]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead568, dead576, dead593, dead605, dead777, dead846])

def pool1190 : List FTab := [63,4032,266305,782466,1065220,2880138,4260880,16515072]

set_option maxHeartbeats 0 in
theorem dead1190 : fits 7 pool1190 = false :=
  replay_node (cs := [pool577,pool594,pool607,pool778,pool847]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead577, dead594, dead607, dead778, dead847])

def pool1191 : List FTab := [63,4032,266305,782466,1065220,4260880,6391320,16515072]

set_option maxHeartbeats 0 in
theorem dead1191 : fits 7 pool1191 = false :=
  replay_node (cs := [pool595,pool779,pool848]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead595, dead779, dead848])

def pool1192 : List FTab := [63,4032,266305,782466,1065220,4260880,16515072,16548360]

set_option maxHeartbeats 0 in
theorem dead1192 : fits 7 pool1192 = false :=
  replay_node (cs := [pool578,pool579,pool596,pool849]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead578, dead579, dead596, dead849])

def pool1193 : List FTab := [63,4032,266305,782466,1065220,6391320,8521760,16515072]

set_option maxHeartbeats 0 in
theorem dead1193 : fits 7 pool1193 = false :=
  replay_node (cs := [pool597,pool780,pool850]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead597, dead780, dead850])

def pool1194 : List FTab := [63,4032,266305,782466,1065220,6391320,16515072]

set_option maxHeartbeats 0 in
theorem dead1194 : fits 7 pool1194 = false :=
  replay_node (cs := [pool477,pool485,pool572,pool573,pool574,pool577,pool578,pool580,pool581,pool582,pool598,pool599,pool601,pool611,pool616,pool625,pool728,pool767,pool781,pool851]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead477, dead485, dead572, dead573, dead574, dead577, dead578, dead580, dead581, dead582, dead598, dead599, dead601, dead611, dead616, dead625, dead728, dead767, dead781, dead851])

def pool1195 : List FTab := [63,4032,266305,782466,1065220,6391320,16515072,16777215]

set_option maxHeartbeats 0 in
theorem dead1195 : fits 7 pool1195 = false :=
  replay_node (cs := [pool600,pool782,pool852]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead600, dead782, dead852])

def pool1196 : List FTab := [63,4032,266305,782466,1065279,2130440,4260880,16515072]

set_option maxHeartbeats 0 in
theorem dead1196 : fits 7 pool1196 = false :=
  replay_node (cs := [pool580,pool584,pool783,pool853,pool934,pool935,pool937,pool951]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead580, dead584, dead783, dead853, dead934, dead935, dead937, dead951])

def pool1197 : List FTab := [63,4032,266305,782466,1068996,2130440,4260880,16515072]

set_option maxHeartbeats 0 in
theorem dead1197 : fits 7 pool1197 = false :=
  replay_node (cs := [pool467,pool473,pool581,pool854]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead467, dead473, dead581, dead854])

def pool1198 : List FTab := [63,4032,266305,782466,1331525,2130440,4260880,16515072]

set_option maxHeartbeats 0 in
theorem dead1198 : fits 7 pool1198 = false :=
  replay_node (cs := [pool582,pool784,pool855]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead582, dead784, dead855])

def pool1199 : List FTab := [63,4032,266305,782466,2130440,4260880,8521760,16531716]

set_option maxHeartbeats 0 in
theorem dead1199 : fits 7 pool1199 = false :=
  replay_node (cs := [pool597]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead597])

def pool1200 : List FTab := [63,4032,266305,782466,2130440,4260880,16515072,16531716]

set_option maxHeartbeats 0 in
theorem dead1200 : fits 7 pool1200 = false :=
  replay_node (cs := [pool590,pool596,pool598,pool857]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead590, dead596, dead598, dead857])

def pool1201 : List FTab := [63,4032,266305,782466,2130440,4260880,16531716]

set_option maxHeartbeats 0 in
theorem dead1201 : fits 7 pool1201 = false :=
  replay_node (cs := [pool464,pool470,pool584,pool585,pool588,pool589,pool591,pool594,pool595,pool599,pool602,pool612,pool626,pool729]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead464, dead470, dead584, dead585, dead588, dead589, dead591, dead594, dead595, dead599, dead602, dead612, dead626, dead729])

def pool1202 : List FTab := [63,4032,266305,782466,2130440,4260880,16531716,16777215]

set_option maxHeartbeats 0 in
theorem dead1202 : fits 7 pool1202 = false :=
  replay_node (cs := [pool600]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead600])

def pool1203 : List FTab := [63,4032,266305,782527,1065220,2130440,4260880,16515072]

set_option maxHeartbeats 0 in
theorem dead1203 : fits 7 pool1203 = false :=
  replay_node (cs := [pool601,pool602,pool785,pool858,pool936,pool937,pool952,pool980]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead601, dead602, dead785, dead858, dead936, dead937, dead952, dead980])

def pool1204 : List FTab := [63,4032,266367,532610,1065220,2130440,4453392,16515072]

set_option maxHeartbeats 0 in
theorem dead1204 : fits 7 pool1204 = false :=
  replay_node (cs := [pool609,pool610,pool786,pool859,pool938,pool939,pool940,pool944,pool946]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead609, dead610, dead786, dead859, dead938, dead939, dead940, dead944, dead946])

def pool1205 : List FTab := [63,4032,266367,532610,1065220,2355720,4260880,16515072]

set_option maxHeartbeats 0 in
theorem dead1205 : fits 7 pool1205 = false :=
  replay_node (cs := [pool608,pool610,pool787,pool860,pool941,pool942,pool943,pool945,pool947]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead608, dead610, dead787, dead860, dead941, dead942, dead943, dead945, dead947])

def pool1206 : List FTab := [63,4032,266367,782466,1065220,2130440,4260880,16515072]

set_option maxHeartbeats 0 in
theorem dead1206 : fits 7 pool1206 = false :=
  replay_node (cs := [pool611,pool612,pool788,pool861,pool948,pool949,pool950,pool951,pool952]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead611, dead612, dead788, dead861, dead948, dead949, dead950, dead951, dead952])

def pool1207 : List FTab := [63,4032,270273,532610,1065220,2130440,4453392,16515072]

set_option maxHeartbeats 0 in
theorem dead1207 : fits 7 pool1207 = false :=
  replay_node (cs := [pool468,pool614,pool615,pool829]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead468, dead614, dead615, dead829])

def pool1208 : List FTab := [63,4032,270273,532610,1065220,2355720,4260880,16515072]

set_option maxHeartbeats 0 in
theorem dead1208 : fits 7 pool1208 = false :=
  replay_node (cs := [pool474,pool613,pool615,pool830]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead474, dead613, dead615, dead830])

def pool1209 : List FTab := [63,4032,270273,782466,1065220,2130440,4260880,16515072]

set_option maxHeartbeats 0 in
theorem dead1209 : fits 7 pool1209 = false :=
  replay_node (cs := [pool469,pool475,pool616,pool854]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead469, dead475, dead616, dead854])

def pool1210 : List FTab := [63,4095,258048,266305,532610,1065220,2130440,16581648]

set_option maxHeartbeats 0 in
theorem dead1210 : fits 7 pool1210 = false :=
  replay_node (cs := [pool620,pool622,pool713,pool953,pool954,pool961,pool965]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead620, dead622, dead713, dead953, dead954, dead961, dead965])

def pool1211 : List FTab := [63,4095,258048,266305,532610,1065220,4260880,16548360]

set_option maxHeartbeats 0 in
theorem dead1211 : fits 7 pool1211 = false :=
  replay_node (cs := [pool620,pool623,pool714,pool955,pool956,pool962,pool966]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead620, dead623, dead714, dead955, dead956, dead962, dead966])

def pool1212 : List FTab := [63,4095,258048,266305,532610,1065220,6391320,16515072]

set_option maxHeartbeats 0 in
theorem dead1212 : fits 7 pool1212 = false :=
  replay_node (cs := [pool620,pool621,pool624,pool625,pool653,pool715,pool957,pool958,pool963,pool967]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead620, dead621, dead624, dead625, dead653, dead715, dead957, dead958, dead963, dead967])

def pool1213 : List FTab := [63,4095,258048,266305,532610,2130440,4260880,16531716]

set_option maxHeartbeats 0 in
theorem dead1213 : fits 7 pool1213 = false :=
  replay_node (cs := [pool621,pool626,pool959,pool960,pool964,pool968]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead621, dead626, dead959, dead960, dead964, dead968])

def pool1214 : List FTab := [63,4095,266305,532610,1065220,2130440,4453392,16515072]

set_option maxHeartbeats 0 in
theorem dead1214 : fits 7 pool1214 = false :=
  replay_node (cs := [pool623,pool624,pool761,pool859,pool969,pool970,pool971,pool975]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead623, dead624, dead761, dead859, dead969, dead970, dead971, dead975])

def pool1215 : List FTab := [63,4095,266305,532610,1065220,2355720,4260880,16515072]

set_option maxHeartbeats 0 in
theorem dead1215 : fits 7 pool1215 = false :=
  replay_node (cs := [pool622,pool624,pool762,pool860,pool972,pool973,pool974,pool976]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead622, dead624, dead762, dead860, dead972, dead973, dead974, dead976])

def pool1216 : List FTab := [63,4095,266305,782466,1065220,2130440,4260880,16515072]

set_option maxHeartbeats 0 in
theorem dead1216 : fits 7 pool1216 = false :=
  replay_node (cs := [pool625,pool626,pool783,pool861,pool977,pool978,pool979,pool980]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead625, dead626, dead783, dead861, dead977, dead978, dead979, dead980])

def pool1217 : List FTab := [63,16384,258048,270273,532610,2130440,4260880,16515072]

set_option maxHeartbeats 0 in
theorem dead1217 : fits 7 pool1217 = false :=
  replay_node (cs := [pool627,pool628,pool629,pool630,pool631,pool632,pool702,pool716,pool981]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead627, dead628, dead629, dead630, dead631, dead632, dead702, dead716, dead981])

def pool1218 : List FTab := [63,20416,258048,266305,532610,2130440,4260880,16515072]

set_option maxHeartbeats 0 in
theorem dead1218 : fits 7 pool1218 = false :=
  replay_node (cs := [pool633,pool634,pool635,pool636,pool637,pool638,pool716]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead633, dead634, dead635, dead636, dead637, dead638, dead716])

def pool1219 : List FTab := [63,258048,266305,270273,532610,1065220,2130440,16581648]

set_option maxHeartbeats 0 in
theorem dead1219 : fits 7 pool1219 = false :=
  replay_node (cs := [pool640,pool696,pool725]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead640, dead696, dead725])

def pool1220 : List FTab := [63,258048,266305,270273,532610,1065220,4260880,16548360]

set_option maxHeartbeats 0 in
theorem dead1220 : fits 7 pool1220 = false :=
  replay_node (cs := [pool640,pool697,pool726]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead640, dead697, dead726])

def pool1221 : List FTab := [63,258048,266305,270273,532610,1065220,6391320,16515072]

set_option maxHeartbeats 0 in
theorem dead1221 : fits 7 pool1221 = false :=
  replay_node (cs := [pool640,pool641,pool654,pool698,pool727,pool728]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead640, dead641, dead654, dead698, dead727, dead728])

def pool1222 : List FTab := [63,258048,266305,270273,532610,2130440,4260880,16531716]

set_option maxHeartbeats 0 in
theorem dead1222 : fits 7 pool1222 = false :=
  replay_node (cs := [pool641,pool729]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead641, dead729])

def pool1223 : List FTab := [63,258048,266305,532610,1065220,1068996,6391320,16515072]

set_option maxHeartbeats 0 in
theorem dead1223 : fits 7 pool1223 = false :=
  replay_node (cs := [pool645,pool731,pool767]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead645, dead731, dead767])

def pool1224 : List FTab := [63,258048,266305,532610,1065220,6391320,8523744,16515072]

set_option maxHeartbeats 0 in
theorem dead1224 : fits 7 pool1224 = false :=
  replay_node (cs := [pool655]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead655])

def pool1225 : List FTab := [63,258048,266305,532610,1068996,2130440,4260880,16515135]

set_option maxHeartbeats 0 in
theorem dead1225 : fits 7 pool1225 = false :=
  replay_node (cs := [pool644,pool732,pool741,pool768,pool985,pool989,pool1004]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead644, dead732, dead741, dead768, dead985, dead989, dead1004])

def pool1226 : List FTab := [63,258048,266305,532610,1068996,2130440,4260880,16531716]

set_option maxHeartbeats 0 in
theorem dead1226 : fits 7 pool1226 = false :=
  replay_node (cs := [pool645,pool733,pool742,pool769]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead645, dead733, dead742, dead769])

def pool1227 : List FTab := [63,258048,266305,532610,1068996,2130440,4260880,16548360]

set_option maxHeartbeats 0 in
theorem dead1227 : fits 7 pool1227 = false :=
  replay_node (cs := [pool646,pool734,pool743]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead646, dead734, dead743])

def pool1228 : List FTab := [63,258048,266305,532610,1068996,2130440,4260880,16581648]

set_option maxHeartbeats 0 in
theorem dead1228 : fits 7 pool1228 = false :=
  replay_node (cs := [pool647,pool735,pool744]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead647, dead735, dead744])

def pool1229 : List FTab := [63,258048,266305,532610,1068996,2130440,4260880,16648224]

set_option maxHeartbeats 0 in
theorem dead1229 : fits 7 pool1229 = false :=
  replay_node (cs := [pool649,pool736,pool745]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead649, dead736, dead745])

def pool1230 : List FTab := [63,258048,266305,532610,1068996,2130440,4260927,16515072]

set_option maxHeartbeats 0 in
theorem dead1230 : fits 7 pool1230 = false :=
  replay_node (cs := [pool650,pool737,pool746,pool770,pool982,pool983,pool986,pool990]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead650, dead737, dead746, dead770, dead982, dead983, dead986, dead990])

def pool1231 : List FTab := [63,258048,266305,532610,1068996,2130440,4453392,16515072]

set_option maxHeartbeats 0 in
theorem dead1231 : fits 7 pool1231 = false :=
  replay_node (cs := [pool651,pool747,pool771]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead651, dead747, dead771])

def pool1232 : List FTab := [63,258048,266305,532610,1068996,2130440,4793490,16515072]

set_option maxHeartbeats 0 in
theorem dead1232 : fits 7 pool1232 = false :=
  replay_node (cs := [pool652,pool660,pool738,pool748,pool772]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead652, dead660, dead738, dead748, dead772])

def pool1233 : List FTab := [63,258048,266305,532610,1068996,2130440,6391320,16515072]

set_option maxHeartbeats 0 in
theorem dead1233 : fits 7 pool1233 = false :=
  replay_node (cs := [pool646,pool739,pool749,pool774]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead646, dead739, dead749, dead774])

def pool1234 : List FTab := [63,258048,266305,532610,1068996,2130495,4260880,16515072]

set_option maxHeartbeats 0 in
theorem dead1234 : fits 7 pool1234 = false :=
  replay_node (cs := [pool650,pool740,pool751,pool775,pool982,pool984,pool987,pool991]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead650, dead740, dead751, dead775, dead982, dead984, dead987, dead991])

def pool1235 : List FTab := [63,258048,266305,532610,1068996,2355720,4260880,16515072]

set_option maxHeartbeats 0 in
theorem dead1235 : fits 7 pool1235 = false :=
  replay_node (cs := [pool651,pool747,pool776]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead651, dead747, dead776])

def pool1236 : List FTab := [63,258048,266305,532610,1068996,2663050,4260880,16515072]

set_option maxHeartbeats 0 in
theorem dead1236 : fits 7 pool1236 = false :=
  replay_node (cs := [pool652,pool660,pool752,pool753,pool777]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead652, dead660, dead752, dead753, dead777])

def pool1237 : List FTab := [63,258048,266305,532610,1068996,4260880,6391320,16515072]

set_option maxHeartbeats 0 in
theorem dead1237 : fits 7 pool1237 = false :=
  replay_node (cs := [pool647,pool754,pool755,pool779]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead647, dead754, dead755, dead779])

def pool1238 : List FTab := [63,258048,266305,532610,1068996,6391320,8521760,16515072]

set_option maxHeartbeats 0 in
theorem dead1238 : fits 7 pool1238 = false :=
  replay_node (cs := [pool649,pool758,pool780]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead649, dead758, dead780])

def pool1239 : List FTab := [63,258048,266305,532610,1068996,6391320,16515072]

set_option maxHeartbeats 0 in
theorem dead1239 : fits 7 pool1239 = false :=
  replay_node (cs := [pool478,pool644,pool648,pool650,pool651,pool652,pool653,pool654,pool656,pool659,pool661,pool717,pool730,pool757,pool759,pool781]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead478, dead644, dead648, dead650, dead651, dead652, dead653, dead654, dead656, dead659, dead661, dead717, dead730, dead757, dead759, dead781])

def pool1240 : List FTab := [63,258048,266305,532610,1068996,6391320,16515072,16777215]

set_option maxHeartbeats 0 in
theorem dead1240 : fits 7 pool1240 = false :=
  replay_node (cs := [pool760,pool782]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead760, dead782])

def pool1241 : List FTab := [63,258048,266305,532610,1069055,2130440,4260880,16515072]

set_option maxHeartbeats 0 in
theorem dead1241 : fits 7 pool1241 = false :=
  replay_node (cs := [pool653,pool761,pool762,pool783,pool983,pool984,pool988,pool1005]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead653, dead761, dead762, dead783, dead983, dead984, dead988, dead1005])

def pool1242 : List FTab := [63,258048,266305,532610,1335237,2130440,4260880,16515072]

set_option maxHeartbeats 0 in
theorem dead1242 : fits 7 pool1242 = false :=
  replay_node (cs := [pool654,pool763,pool764,pool784]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead654, dead763, dead764, dead784])

def pool1243 : List FTab := [63,258048,266305,532610,2130440,4260880,8523744,16531716]

set_option maxHeartbeats 0 in
theorem dead1243 : fits 7 pool1243 = false :=
  replay_node (cs := [pool655]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead655])

def pool1244 : List FTab := [63,258048,266305,532671,1068996,2130440,4260880,16515072]

set_option maxHeartbeats 0 in
theorem dead1244 : fits 7 pool1244 = false :=
  replay_node (cs := [pool656,pool765,pool766,pool785,pool985,pool986,pool987,pool988,pool992]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead656, dead765, dead766, dead785, dead985, dead986, dead987, dead988, dead992])

def pool1245 : List FTab := [63,258048,266305,782466,1068996,2130440,4260880,16515072]

set_option maxHeartbeats 0 in
theorem dead1245 : fits 7 pool1245 = false :=
  replay_node (cs := [pool659,pool771,pool776]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead659, dead771, dead776])

def pool1246 : List FTab := [63,258048,266367,532610,1068996,2130440,4260880,16515072]

set_option maxHeartbeats 0 in
theorem dead1246 : fits 7 pool1246 = false :=
  replay_node (cs := [pool661,pool786,pool787,pool788,pool989,pool990,pool991,pool992,pool1006]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead661, dead786, dead787, dead788, dead989, dead990, dead991, dead992, dead1006])

def pool1247 : List FTab := [63,258048,270273,532610,1065220,2130440,4260880,16515135]

set_option maxHeartbeats 0 in
theorem dead1247 : fits 7 pool1247 = false :=
  replay_node (cs := [pool663,pool670,pool676,pool793,pool800,pool837,pool996,pool1000,pool1007]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead663, dead670, dead676, dead793, dead800, dead837, dead996, dead1000, dead1007])

def pool1248 : List FTab := [63,258048,270273,532610,1065220,2130440,4260880,16548360]

set_option maxHeartbeats 0 in
theorem dead1248 : fits 7 pool1248 = false :=
  replay_node (cs := [pool664,pool677,pool794,pool801]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead664, dead677, dead794, dead801])

def pool1249 : List FTab := [63,258048,270273,532610,1065220,2130440,4260880,16581648]

set_option maxHeartbeats 0 in
theorem dead1249 : fits 7 pool1249 = false :=
  replay_node (cs := [pool671,pool678,pool795,pool802]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead671, dead678, dead795, dead802])

def pool1250 : List FTab := [63,258048,270273,532610,1065220,2130440,4260927,16515072]

set_option maxHeartbeats 0 in
theorem dead1250 : fits 7 pool1250 = false :=
  replay_node (cs := [pool663,pool672,pool680,pool796,pool803,pool838,pool993,pool994,pool997,pool1001]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead663, dead672, dead680, dead796, dead803, dead838, dead993, dead994, dead997, dead1001])

def pool1251 : List FTab := [63,258048,270273,532610,1065220,2130440,4453392,16515072]

set_option maxHeartbeats 0 in
theorem dead1251 : fits 7 pool1251 = false :=
  replay_node (cs := [pool630,pool674,pool681,pool804,pool839]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead630, dead674, dead681, dead804, dead839])

def pool1252 : List FTab := [63,258048,270273,532610,1065220,2130440,4793490,16515072]

set_option maxHeartbeats 0 in
theorem dead1252 : fits 7 pool1252 = false :=
  replay_node (cs := [pool675,pool682,pool712,pool797,pool805,pool840]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead675, dead682, dead712, dead797, dead805, dead840])

def pool1253 : List FTab := [63,258048,270273,532610,1065220,2130440,6391320,16515072]

set_option maxHeartbeats 0 in
theorem dead1253 : fits 7 pool1253 = false :=
  replay_node (cs := [pool664,pool677,pool798,pool806,pool842]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead664, dead677, dead798, dead806, dead842])

def pool1254 : List FTab := [63,258048,270273,532610,1065220,2130440,8521760,16581648]

set_option maxHeartbeats 0 in
theorem dead1254 : fits 7 pool1254 = false :=
  replay_node (cs := [pool683,pool808]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead683, dead808])

def pool1255 : List FTab := [63,258048,270273,532610,1065220,2130440,16515072,16581648]

set_option maxHeartbeats 0 in
theorem dead1255 : fits 7 pool1255 = false :=
  replay_node (cs := [pool684,pool685,pool703,pool809,pool843]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead684, dead685, dead703, dead809, dead843])

def pool1256 : List FTab := [63,258048,270273,532610,1065220,2130440,16581648]

set_option maxHeartbeats 0 in
theorem dead1256 : fits 7 pool1256 = false :=
  replay_node (cs := [pool465,pool627,pool663,pool664,pool665,pool667,pool668,pool687,pool688,pool690,pool699,pool706,pool713,pool718,pool789,pool792,pool810]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead465, dead627, dead663, dead664, dead665, dead667, dead668, dead687, dead688, dead690, dead699, dead706, dead713, dead718, dead789, dead792, dead810])

def pool1257 : List FTab := [63,258048,270273,532610,1065220,2130440,16581648,16777215]

set_option maxHeartbeats 0 in
theorem dead1257 : fits 7 pool1257 = false :=
  replay_node (cs := [pool689,pool811]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead689, dead811])

def pool1258 : List FTab := [63,258048,270273,532610,1065220,2130495,4260880,16515072]

set_option maxHeartbeats 0 in
theorem dead1258 : fits 7 pool1258 = false :=
  replay_node (cs := [pool665,pool670,pool680,pool799,pool812,pool844,pool993,pool995,pool998,pool1002]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead665, dead670, dead680, dead799, dead812, dead844, dead993, dead995, dead998, dead1002])

def pool1259 : List FTab := [63,258048,270273,532610,1065220,2355720,4260880,16515072]

set_option maxHeartbeats 0 in
theorem dead1259 : fits 7 pool1259 = false :=
  replay_node (cs := [pool631,pool667,pool681,pool804,pool845]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead631, dead667, dead681, dead804, dead845])

def pool1260 : List FTab := [63,258048,270273,532610,1065220,2663050,4260880,16515072]

set_option maxHeartbeats 0 in
theorem dead1260 : fits 7 pool1260 = false :=
  replay_node (cs := [pool668,pool682,pool712,pool813,pool814,pool846]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead668, dead682, dead712, dead813, dead814, dead846])

def pool1261 : List FTab := [63,258048,270273,532610,1065220,4260880,6391320,16515072]

set_option maxHeartbeats 0 in
theorem dead1261 : fits 7 pool1261 = false :=
  replay_node (cs := [pool671,pool678,pool816,pool817,pool848]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead671, dead678, dead816, dead817, dead848])

def pool1262 : List FTab := [63,258048,270273,532610,1065220,4260880,8521760,16548360]

set_option maxHeartbeats 0 in
theorem dead1262 : fits 7 pool1262 = false :=
  replay_node (cs := [pool683,pool819]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead683, dead819])

def pool1263 : List FTab := [63,258048,270273,532610,1065220,4260880,16515072,16548360]

set_option maxHeartbeats 0 in
theorem dead1263 : fits 7 pool1263 = false :=
  replay_node (cs := [pool684,pool685,pool704,pool820,pool849]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead684, dead685, dead704, dead820, dead849])

def pool1264 : List FTab := [63,258048,270273,532610,1065220,4260880,16548360]

set_option maxHeartbeats 0 in
theorem dead1264 : fits 7 pool1264 = false :=
  replay_node (cs := [pool471,pool628,pool670,pool671,pool672,pool674,pool675,pool686,pool688,pool691,pool700,pool707,pool714,pool719,pool790,pool815,pool821]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead471, dead628, dead670, dead671, dead672, dead674, dead675, dead686, dead688, dead691, dead700, dead707, dead714, dead719, dead790, dead815, dead821])

def pool1265 : List FTab := [63,258048,270273,532610,1065220,4260880,16548360,16777215]

set_option maxHeartbeats 0 in
theorem dead1265 : fits 7 pool1265 = false :=
  replay_node (cs := [pool689,pool822]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead689, dead822])

def pool1266 : List FTab := [63,258048,270273,532610,1065220,6391320,8521760,16515072]

set_option maxHeartbeats 0 in
theorem dead1266 : fits 7 pool1266 = false :=
  replay_node (cs := [pool683,pool824,pool850]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead683, dead824, dead850])

def pool1267 : List FTab := [63,258048,270273,532610,1065220,6391320,16515072]

set_option maxHeartbeats 0 in
theorem dead1267 : fits 7 pool1267 = false :=
  replay_node (cs := [pool479,pool629,pool676,pool679,pool680,pool681,pool682,pool684,pool688,pool692,pool701,pool705,pool708,pool711,pool715,pool720,pool791,pool823,pool825,pool851]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead479, dead629, dead676, dead679, dead680, dead681, dead682, dead684, dead688, dead692, dead701, dead705, dead708, dead711, dead715, dead720, dead791, dead823, dead825, dead851])

def pool1268 : List FTab := [63,258048,270273,532610,1065220,6391320,16515072,16777215]

set_option maxHeartbeats 0 in
theorem dead1268 : fits 7 pool1268 = false :=
  replay_node (cs := [pool689,pool826,pool852]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead689, dead826, dead852])

def pool1269 : List FTab := [63,258048,270273,532610,1065279,2130440,4260880,16515072]

set_option maxHeartbeats 0 in
theorem dead1269 : fits 7 pool1269 = false :=
  replay_node (cs := [pool690,pool691,pool692,pool827,pool828,pool853,pool994,pool995,pool999,pool1008]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead690, dead691, dead692, dead827, dead828, dead853, dead994, dead995, dead999, dead1008])

def pool1270 : List FTab := [63,258048,270273,532610,1068996,2130440,4260880,16515072]

set_option maxHeartbeats 0 in
theorem dead1270 : fits 7 pool1270 = false :=
  replay_node (cs := [pool693,pool694,pool695,pool829,pool830,pool854]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead693, dead694, dead695, dead829, dead830, dead854])

def pool1271 : List FTab := [63,258048,270273,532610,1331525,2130440,4260880,16515072]

set_option maxHeartbeats 0 in
theorem dead1271 : fits 7 pool1271 = false :=
  replay_node (cs := [pool639,pool696,pool697,pool698,pool831,pool832,pool855]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead639, dead696, dead697, dead698, dead831, dead832, dead855])

def pool1272 : List FTab := [63,258048,270273,532610,1335237,2130440,4260880,16515072]

set_option maxHeartbeats 0 in
theorem dead1272 : fits 7 pool1272 = false :=
  replay_node (cs := [pool639,pool699,pool700,pool701,pool833,pool834,pool856]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead639, dead699, dead700, dead701, dead833, dead834, dead856])

def pool1273 : List FTab := [63,258048,270273,532610,2130440,4260880,16515072,16531716]

set_option maxHeartbeats 0 in
theorem dead1273 : fits 7 pool1273 = false :=
  replay_node (cs := [pool703,pool704,pool705,pool857]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead703, dead704, dead705, dead857])

def pool1274 : List FTab := [63,258048,270273,532671,1065220,2130440,4260880,16515072]

set_option maxHeartbeats 0 in
theorem dead1274 : fits 7 pool1274 = false :=
  replay_node (cs := [pool706,pool707,pool708,pool835,pool836,pool858,pool996,pool997,pool998,pool999,pool1003]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead706, dead707, dead708, dead835, dead836, dead858, dead996, dead997, dead998, dead999, dead1003])

def pool1275 : List FTab := [63,258048,270273,782466,1065220,2130440,4260880,16515072]

set_option maxHeartbeats 0 in
theorem dead1275 : fits 7 pool1275 = false :=
  replay_node (cs := [pool632,pool711,pool839,pool845]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead632, dead711, dead839, dead845])

def pool1276 : List FTab := [63,258048,270335,532610,1065220,2130440,4260880,16515072]

set_option maxHeartbeats 0 in
theorem dead1276 : fits 7 pool1276 = false :=
  replay_node (cs := [pool713,pool714,pool715,pool859,pool860,pool861,pool1000,pool1001,pool1002,pool1003,pool1009]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead713, dead714, dead715, dead859, dead860, dead861, dead1000, dead1001, dead1002, dead1003, dead1009])

def pool1277 : List FTab := [63,258111,266305,532610,1068996,2130440,4260880,16515072]

set_option maxHeartbeats 0 in
theorem dead1277 : fits 7 pool1277 = false :=
  replay_node (cs := [pool717,pool737,pool751,pool785,pool1004,pool1005,pool1006]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead717, dead737, dead751, dead785, dead1004, dead1005, dead1006])

def pool1278 : List FTab := [63,258111,270273,532610,1065220,2130440,4260880,16515072]

set_option maxHeartbeats 0 in
theorem dead1278 : fits 7 pool1278 = false :=
  replay_node (cs := [pool718,pool719,pool720,pool796,pool812,pool858,pool1007,pool1008,pool1009]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead718, dead719, dead720, dead796, dead812, dead858, dead1007, dead1008, dead1009])

def pool1279 : List FTab := [63,266305,270273,532610,1065220,2130440,4453392,16515072]

set_option maxHeartbeats 0 in
theorem dead1279 : fits 7 pool1279 = false :=
  replay_node (cs := [pool726,pool727,pool763,pool831]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead726, dead727, dead763, dead831])

def pool1280 : List FTab := [63,266305,270273,532610,1065220,2355720,4260880,16515072]

set_option maxHeartbeats 0 in
theorem dead1280 : fits 7 pool1280 = false :=
  replay_node (cs := [pool725,pool727,pool764,pool832]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead725, dead727, dead764, dead832])

def pool1281 : List FTab := [63,266305,270273,782466,1065220,2130440,4260880,16515072]

set_option maxHeartbeats 0 in
theorem dead1281 : fits 7 pool1281 = false :=
  replay_node (cs := [pool728,pool729,pool784,pool855]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead728, dead729, dead784, dead855])

def pool1282 : List FTab := [63,266305,532610,782466,1068996,2130440,4260880,16515072]

set_option maxHeartbeats 0 in
theorem dead1282 : fits 7 pool1282 = false :=
  replay_node (cs := [pool730,pool738,pool753,pool772,pool777]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead730, dead738, dead753, dead772, dead777])

def pool1283 : List FTab := [63,266305,532610,1065220,1068996,2130440,4453392,16515072]

set_option maxHeartbeats 0 in
theorem dead1283 : fits 7 pool1283 = false :=
  replay_node (cs := [pool731,pool733]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead731, dead733])

def pool1284 : List FTab := [63,266305,532610,1065220,1068996,2355720,4260880,16515072]

set_option maxHeartbeats 0 in
theorem dead1284 : fits 7 pool1284 = false :=
  replay_node (cs := [pool731,pool742]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead731, dead742])

def pool1285 : List FTab := [63,266305,532610,1068996,2130440,2355720,4260880,16515072]

set_option maxHeartbeats 0 in
theorem dead1285 : fits 7 pool1285 = false :=
  replay_node (cs := [pool739,pool743,pool749]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead739, dead743, dead749])

def pool1286 : List FTab := [63,266305,532610,1068996,2130440,4260880,4453392,16515072]

set_option maxHeartbeats 0 in
theorem dead1286 : fits 7 pool1286 = false :=
  replay_node (cs := [pool735,pool754,pool755]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead735, dead754, dead755])

def pool1287 : List FTab := [63,266305,532610,1068996,2130440,4453392,8521760,16515072]

set_option maxHeartbeats 0 in
theorem dead1287 : fits 7 pool1287 = false :=
  replay_node (cs := [pool736,pool758]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead736, dead758])

def pool1288 : List FTab := [63,266305,532610,1068996,2130440,4453392,16515072]

set_option maxHeartbeats 0 in
theorem dead1288 : fits 7 pool1288 = false :=
  replay_node (cs := [pool466,pool732,pool734,pool737,pool738,pool739,pool740,pool752,pool756,pool759,pool761,pool763,pool765,pool786]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead466, dead732, dead734, dead737, dead738, dead739, dead740, dead752, dead756, dead759, dead761, dead763, dead765, dead786])

def pool1289 : List FTab := [63,266305,532610,1068996,2130440,4453392,16515072,16777215]

set_option maxHeartbeats 0 in
theorem dead1289 : fits 7 pool1289 = false :=
  replay_node (cs := [pool760]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead760])

def pool1290 : List FTab := [63,266305,532610,1068996,2355720,4260880,8521760,16515072]

set_option maxHeartbeats 0 in
theorem dead1290 : fits 7 pool1290 = false :=
  replay_node (cs := [pool745,pool758]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead745, dead758])

def pool1291 : List FTab := [63,266305,532610,1068996,2355720,4260880,16515072]

set_option maxHeartbeats 0 in
theorem dead1291 : fits 7 pool1291 = false :=
  replay_node (cs := [pool472,pool741,pool744,pool746,pool748,pool750,pool751,pool753,pool754,pool759,pool762,pool764,pool766,pool787]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead472, dead741, dead744, dead746, dead748, dead750, dead751, dead753, dead754, dead759, dead762, dead764, dead766, dead787])

def pool1292 : List FTab := [63,266305,532610,1068996,2355720,4260880,16515072,16777215]

set_option maxHeartbeats 0 in
theorem dead1292 : fits 7 pool1292 = false :=
  replay_node (cs := [pool760]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead760])

def pool1293 : List FTab := [63,266305,782466,1065220,1068996,2130440,4260880,16515072]

set_option maxHeartbeats 0 in
theorem dead1293 : fits 7 pool1293 = false :=
  replay_node (cs := [pool767,pool769]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead767, dead769])

def pool1294 : List FTab := [63,266305,782466,1068996,2130440,4260880,8521760,16515072]

set_option maxHeartbeats 0 in
theorem dead1294 : fits 7 pool1294 = false :=
  replay_node (cs := [pool780]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead780])

def pool1295 : List FTab := [63,266305,782466,1068996,2130440,4260880,16515072]

set_option maxHeartbeats 0 in
theorem dead1295 : fits 7 pool1295 = false :=
  replay_node (cs := [pool467,pool473,pool768,pool770,pool773,pool774,pool775,pool778,pool779,pool781,pool783,pool784,pool785,pool788]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead467, dead473, dead768, dead770, dead773, dead774, dead775, dead778, dead779, dead781, dead783, dead784, dead785, dead788])

def pool1296 : List FTab := [63,266305,782466,1068996,2130440,4260880,16515072,16777215]

set_option maxHeartbeats 0 in
theorem dead1296 : fits 7 pool1296 = false :=
  replay_node (cs := [pool782]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead782])

def pool1297 : List FTab := [63,270273,532610,782466,1065220,2130440,4260880,16515072]

set_option maxHeartbeats 0 in
theorem dead1297 : fits 7 pool1297 = false :=
  replay_node (cs := [pool789,pool790,pool791,pool797,pool814,pool840,pool846]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead789, dead790, dead791, dead797, dead814, dead840, dead846])

def pool1298 : List FTab := [63,270273,532610,1065220,2130440,2355720,4260880,16515072]

set_option maxHeartbeats 0 in
theorem dead1298 : fits 7 pool1298 = false :=
  replay_node (cs := [pool792,pool798,pool801,pool806]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead792, dead798, dead801, dead806])

def pool1299 : List FTab := [63,270273,532610,1065220,2130440,4260880,4453392,16515072]

set_option maxHeartbeats 0 in
theorem dead1299 : fits 7 pool1299 = false :=
  replay_node (cs := [pool795,pool815,pool816,pool817]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead795, dead815, dead816, dead817])

def pool1300 : List FTab := [63,270273,532610,1065220,2130440,4453392,8521760,16515072]

set_option maxHeartbeats 0 in
theorem dead1300 : fits 7 pool1300 = false :=
  replay_node (cs := [pool819,pool824]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead819, dead824])

def pool1301 : List FTab := [63,270273,532610,1065220,2130440,4453392,16515072]

set_option maxHeartbeats 0 in
theorem dead1301 : fits 7 pool1301 = false :=
  replay_node (cs := [pool468,pool630,pool793,pool794,pool796,pool797,pool798,pool799,pool813,pool818,pool820,pool821,pool825,pool827,pool833,pool835,pool859]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead468, dead630, dead793, dead794, dead796, dead797, dead798, dead799, dead813, dead818, dead820, dead821, dead825, dead827, dead833, dead835, dead859])

def pool1302 : List FTab := [63,270273,532610,1065220,2130440,4453392,16515072,16777215]

set_option maxHeartbeats 0 in
theorem dead1302 : fits 7 pool1302 = false :=
  replay_node (cs := [pool822,pool826]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead822, dead826])

def pool1303 : List FTab := [63,270273,532610,1065220,2355720,4260880,8521760,16515072]

set_option maxHeartbeats 0 in
theorem dead1303 : fits 7 pool1303 = false :=
  replay_node (cs := [pool808,pool824]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead808, dead824])

def pool1304 : List FTab := [63,270273,532610,1065220,2355720,4260880,16515072]

set_option maxHeartbeats 0 in
theorem dead1304 : fits 7 pool1304 = false :=
  replay_node (cs := [pool474,pool631,pool800,pool802,pool803,pool805,pool807,pool809,pool810,pool812,pool814,pool816,pool825,pool828,pool834,pool836,pool860]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead474, dead631, dead800, dead802, dead803, dead805, dead807, dead809, dead810, dead812, dead814, dead816, dead825, dead828, dead834, dead836, dead860])

def pool1305 : List FTab := [63,270273,532610,1065220,2355720,4260880,16515072,16777215]

set_option maxHeartbeats 0 in
theorem dead1305 : fits 7 pool1305 = false :=
  replay_node (cs := [pool811,pool826]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead811, dead826])

def pool1306 : List FTab := [63,270273,782466,1065220,2130440,4260880,8521760,16515072]

set_option maxHeartbeats 0 in
theorem dead1306 : fits 7 pool1306 = false :=
  replay_node (cs := [pool850]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead850])

def pool1307 : List FTab := [63,270273,782466,1065220,2130440,4260880,16515072]

set_option maxHeartbeats 0 in
theorem dead1307 : fits 7 pool1307 = false :=
  replay_node (cs := [pool469,pool475,pool632,pool837,pool838,pool841,pool842,pool843,pool844,pool847,pool848,pool849,pool851,pool853,pool856,pool857,pool858,pool861]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead469, dead475, dead632, dead837, dead838, dead841, dead842, dead843, dead844, dead847, dead848, dead849, dead851, dead853, dead856, dead857, dead858, dead861])

def pool1308 : List FTab := [63,270273,782466,1065220,2130440,4260880,16515072,16777215]

set_option maxHeartbeats 0 in
theorem dead1308 : fits 7 pool1308 = false :=
  replay_node (cs := [pool852]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead852])

def pool1309 : List FTab := [575,4032,258048,266305,532610,1065220,4260880,16515072]

set_option maxHeartbeats 0 in
theorem dead1309 : fits 7 pool1309 = false :=
  replay_node (cs := [pool862,pool863,pool864,pool865,pool866,pool867]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead862, dead863, dead864, dead865, dead866, dead867])

def pool1310 : List FTab := [1087,4032,258048,266305,532610,1065220,2130440,16515072]

set_option maxHeartbeats 0 in
theorem dead1310 : fits 7 pool1310 = false :=
  replay_node (cs := [pool868,pool869,pool870,pool871,pool872,pool873]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead868, dead869, dead870, dead871, dead872, dead873])

def pool1311 : List FTab := [4032,16447,258048,266305,532610,2130440,4260880,16515072]

set_option maxHeartbeats 0 in
theorem dead1311 : fits 7 pool1311 = false :=
  replay_node (cs := [pool875,pool876,pool877,pool878,pool879,pool880,pool981]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead875, dead876, dead877, dead878, dead879, dead880, dead981])

def pool1312 : List FTab := [4032,258048,266305,532610,1065220,2130495,4260927,16515072]

set_option maxHeartbeats 0 in
theorem dead1312 : fits 7 pool1312 = false :=
  replay_node (cs := [pool885,pool933,pool982,pool993]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead885, dead933, dead982, dead993])

def pool1313 : List FTab := [4032,258048,266305,532610,1065279,2130440,4260927,16515072]

set_option maxHeartbeats 0 in
theorem dead1313 : fits 7 pool1313 = false :=
  replay_node (cs := [pool883,pool884,pool923,pool925,pool934,pool983,pool994]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead883, dead884, dead923, dead925, dead934, dead983, dead994])

def pool1314 : List FTab := [4032,258048,266305,532610,1065279,2130495,4260880,16515072]

set_option maxHeartbeats 0 in
theorem dead1314 : fits 7 pool1314 = false :=
  replay_node (cs := [pool882,pool884,pool924,pool926,pool935,pool984,pool995]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead882, dead884, dead924, dead926, dead935, dead984, dead995])

def pool1315 : List FTab := [4032,258048,266305,532671,1065220,2130440,4260880,16515135]

set_option maxHeartbeats 0 in
theorem dead1315 : fits 7 pool1315 = false :=
  replay_node (cs := [pool886,pool888,pool890,pool895,pool927,pool929,pool936,pool985,pool996]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead886, dead888, dead890, dead895, dead927, dead929, dead936, dead985, dead996])

def pool1316 : List FTab := [4032,258048,266305,532671,1065220,2130440,4260927,16515072]

set_option maxHeartbeats 0 in
theorem dead1316 : fits 7 pool1316 = false :=
  replay_node (cs := [pool886,pool889,pool891,pool896,pool930,pool986,pool997]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead886, dead889, dead891, dead896, dead930, dead986, dead997])

def pool1317 : List FTab := [4032,258048,266305,532671,1065220,2130495,4260880,16515072]

set_option maxHeartbeats 0 in
theorem dead1317 : fits 7 pool1317 = false :=
  replay_node (cs := [pool887,pool888,pool891,pool897,pool928,pool987,pool998]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead887, dead888, dead891, dead897, dead928, dead987, dead998])

def pool1318 : List FTab := [4032,258048,266305,532671,1065279,2130440,4260880,16515072]

set_option maxHeartbeats 0 in
theorem dead1318 : fits 7 pool1318 = false :=
  replay_node (cs := [pool892,pool893,pool894,pool895,pool931,pool932,pool937,pool988,pool999]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead892, dead893, dead894, dead895, dead931, dead932, dead937, dead988, dead999])

def pool1319 : List FTab := [4032,258048,266367,532610,1065220,2130440,4260880,16515135]

set_option maxHeartbeats 0 in
theorem dead1319 : fits 7 pool1319 = false :=
  replay_node (cs := [pool898,pool900,pool902,pool907,pool938,pool941,pool948,pool989,pool1000]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead898, dead900, dead902, dead907, dead938, dead941, dead948, dead989, dead1000])

def pool1320 : List FTab := [4032,258048,266367,532610,1065220,2130440,4260927,16515072]

set_option maxHeartbeats 0 in
theorem dead1320 : fits 7 pool1320 = false :=
  replay_node (cs := [pool898,pool901,pool903,pool908,pool939,pool942,pool949,pool990,pool1001]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead898, dead901, dead903, dead908, dead939, dead942, dead949, dead990, dead1001])

def pool1321 : List FTab := [4032,258048,266367,532610,1065220,2130495,4260880,16515072]

set_option maxHeartbeats 0 in
theorem dead1321 : fits 7 pool1321 = false :=
  replay_node (cs := [pool899,pool900,pool903,pool909,pool940,pool943,pool950,pool991,pool1002]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead899, dead900, dead903, dead909, dead940, dead943, dead950, dead991, dead1002])

def pool1322 : List FTab := [4032,258048,266367,532610,1065279,2130440,4260880,16515072]

set_option maxHeartbeats 0 in
theorem dead1322 : fits 7 pool1322 = false :=
  replay_node (cs := [pool904,pool905,pool906,pool907,pool944,pool945,pool951]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead904, dead905, dead906, dead907, dead944, dead945, dead951])

def pool1323 : List FTab := [4032,258048,266367,532671,1065220,2130440,4260880,16515072]

set_option maxHeartbeats 0 in
theorem dead1323 : fits 7 pool1323 = false :=
  replay_node (cs := [pool910,pool911,pool912,pool913,pool946,pool947,pool952,pool992,pool1003]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead910, dead911, dead912, dead913, dead946, dead947, dead952, dead992, dead1003])

def pool1324 : List FTab := [4032,258111,266305,532610,1065220,2130440,4260880,16515135]

set_option maxHeartbeats 0 in
theorem dead1324 : fits 7 pool1324 = false :=
  replay_node (cs := [pool914,pool918,pool936,pool1004,pool1007]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead914, dead918, dead936, dead1004, dead1007])

def pool1325 : List FTab := [4032,258111,266305,532610,1065279,2130440,4260880,16515072]

set_option maxHeartbeats 0 in
theorem dead1325 : fits 7 pool1325 = false :=
  replay_node (cs := [pool915,pool916,pool917,pool918,pool923,pool926,pool937,pool1005,pool1008]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead915, dead916, dead917, dead918, dead923, dead926, dead937, dead1005, dead1008])

def pool1326 : List FTab := [4032,258111,266367,532610,1065220,2130440,4260880,16515072]

set_option maxHeartbeats 0 in
theorem dead1326 : fits 7 pool1326 = false :=
  replay_node (cs := [pool919,pool920,pool921,pool922,pool939,pool943,pool952,pool1006,pool1009]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead919, dead920, dead921, dead922, dead939, dead943, dead952, dead1006, dead1009])

def pool1327 : List FTab := [4095,258048,266305,532610,1065220,2130440,4260880,16515135]

set_option maxHeartbeats 0 in
theorem dead1327 : fits 7 pool1327 = false :=
  replay_node (cs := [pool953,pool955,pool957,pool969,pool972,pool977,pool1000]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead953, dead955, dead957, dead969, dead972, dead977, dead1000])

def pool1328 : List FTab := [4095,258048,266305,532610,1065220,2130440,4260927,16515072]

set_option maxHeartbeats 0 in
theorem dead1328 : fits 7 pool1328 = false :=
  replay_node (cs := [pool953,pool956,pool958,pool959,pool970,pool973,pool978,pool983,pool1001]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead953, dead956, dead958, dead959, dead970, dead973, dead978, dead983, dead1001])

def pool1329 : List FTab := [4095,258048,266305,532610,1065220,2130495,4260880,16515072]

set_option maxHeartbeats 0 in
theorem dead1329 : fits 7 pool1329 = false :=
  replay_node (cs := [pool954,pool955,pool958,pool960,pool971,pool974,pool979,pool984,pool1002]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead954, dead955, dead958, dead960, dead971, dead974, dead979, dead984, dead1002])

def pool1330 : List FTab := [4095,258048,266305,532671,1065220,2130440,4260880,16515072]

set_option maxHeartbeats 0 in
theorem dead1330 : fits 7 pool1330 = false :=
  replay_node (cs := [pool961,pool962,pool963,pool964,pool975,pool976,pool980,pool988,pool1003]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead961, dead962, dead963, dead964, dead975, dead976, dead980, dead988, dead1003])

def pool1331 : List FTab := [4095,258111,266305,532610,1065220,2130440,4260880,16515072]

set_option maxHeartbeats 0 in
theorem dead1331 : fits 7 pool1331 = false :=
  replay_node (cs := [pool965,pool966,pool967,pool968,pool970,pool974,pool980,pool1005,pool1009]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead965, dead966, dead967, dead968, dead970, dead974, dead980, dead1005, dead1009])

def pool1332 : List FTab := [0,63,4032,258048,266305,532610,1065220,2130440,16581648]

set_option maxHeartbeats 0 in
theorem dead1332 : fits 8 pool1332 = false :=
  replay_node (cs := [pool1010,pool1012,pool1018]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead1010, dead1012, dead1018])

def pool1333 : List FTab := [0,63,4032,258048,266305,532610,1065220,4260880,16548360]

set_option maxHeartbeats 0 in
theorem dead1333 : fits 8 pool1333 = false :=
  replay_node (cs := [pool1010,pool1013,pool1019]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead1010, dead1013, dead1019])

def pool1334 : List FTab := [0,63,4032,258048,266305,532610,1065220,6391320,16515072]

set_option maxHeartbeats 0 in
theorem dead1334 : fits 8 pool1334 = false :=
  replay_node (cs := [pool1010,pool1011,pool1014,pool1015,pool1017,pool1020]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead1010, dead1011, dead1014, dead1015, dead1017, dead1020])

def pool1335 : List FTab := [0,63,4032,258048,266305,532610,2130440,4260880,16531716]

set_option maxHeartbeats 0 in
theorem dead1335 : fits 8 pool1335 = false :=
  replay_node (cs := [pool1011,pool1016]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead1011, dead1016])

def pool1336 : List FTab := [0,63,4032,266305,532610,1065220,2130440,4453392,16515072]

set_option maxHeartbeats 0 in
theorem dead1336 : fits 8 pool1336 = false :=
  replay_node (cs := [pool1013,pool1014,pool1021,pool1024]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead1013, dead1014, dead1021, dead1024])

def pool1337 : List FTab := [0,63,4032,266305,532610,1065220,2355720,4260880,16515072]

set_option maxHeartbeats 0 in
theorem dead1337 : fits 8 pool1337 = false :=
  replay_node (cs := [pool1012,pool1014,pool1022,pool1025]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead1012, dead1014, dead1022, dead1025])

def pool1338 : List FTab := [0,63,4032,266305,782466,1065220,2130440,4260880,16515072]

set_option maxHeartbeats 0 in
theorem dead1338 : fits 8 pool1338 = false :=
  replay_node (cs := [pool1015,pool1016,pool1023,pool1026]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead1015, dead1016, dead1023, dead1026])

def pool1339 : List FTab := [0,63,258048,266305,532610,1068996,2130440,4260880,16515072]

set_option maxHeartbeats 0 in
theorem dead1339 : fits 8 pool1339 = false :=
  replay_node (cs := [pool1017,pool1021,pool1022,pool1023]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead1017, dead1021, dead1022, dead1023])

def pool1340 : List FTab := [0,63,258048,270273,532610,1065220,2130440,4260880,16515072]

set_option maxHeartbeats 0 in
theorem dead1340 : fits 8 pool1340 = false :=
  replay_node (cs := [pool1018,pool1019,pool1020,pool1024,pool1025,pool1026]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead1018, dead1019, dead1020, dead1024, dead1025, dead1026])

def pool1341 : List FTab := [63,512,4032,258048,266305,532610,1065220,4260880,16515072]

set_option maxHeartbeats 0 in
theorem dead1341 : fits 8 pool1341 = false :=
  replay_node (cs := [pool1027,pool1028,pool1029,pool1030,pool1031,pool1032,pool1054,pool1058,pool1106,pool1123,pool1309]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead1027, dead1028, dead1029, dead1030, dead1031, dead1032, dead1054, dead1058, dead1106, dead1123, dead1309])

def pool1342 : List FTab := [63,1024,4032,258048,266305,532610,1065220,2130440,16515072]

set_option maxHeartbeats 0 in
theorem dead1342 : fits 8 pool1342 = false :=
  replay_node (cs := [pool1033,pool1034,pool1035,pool1036,pool1037,pool1038,pool1047,pool1051,pool1107,pool1124,pool1310]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead1033, dead1034, dead1035, dead1036, dead1037, dead1038, dead1047, dead1051, dead1107, dead1124, dead1310])

def pool1343 : List FTab := [63,4032,16384,258048,266305,532610,2130440,4260880,16515072]

set_option maxHeartbeats 0 in
theorem dead1343 : fits 8 pool1343 = false :=
  replay_node (cs := [pool1040,pool1041,pool1042,pool1043,pool1044,pool1045,pool1086,pool1118,pool1217,pool1218,pool1311]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead1040, dead1041, dead1042, dead1043, dead1044, dead1045, dead1086, dead1118, dead1217, dead1218, dead1311])

def pool1344 : List FTab := [63,4032,258048,266305,532610,1065220,2130440,4260880,16515135]

set_option maxHeartbeats 0 in
theorem dead1344 : fits 8 pool1344 = false :=
  replay_node (cs := [pool1048,pool1055,pool1061,pool1087,pool1130,pool1140,pool1179,pool1225,pool1247,pool1315,pool1319,pool1324,pool1327]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead1048, dead1055, dead1061, dead1087, dead1130, dead1140, dead1179, dead1225, dead1247, dead1315, dead1319, dead1324, dead1327])

def pool1345 : List FTab := [63,4032,258048,266305,532610,1065220,2130440,4260880,16531716]

set_option maxHeartbeats 0 in
theorem dead1345 : fits 8 pool1345 = false :=
  replay_node (cs := [pool1062,pool1131,pool1141,pool1180,pool1226]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead1062, dead1131, dead1141, dead1180, dead1226])

def pool1346 : List FTab := [63,4032,258048,266305,532610,1065220,2130440,4260880,16548360]

set_option maxHeartbeats 0 in
theorem dead1346 : fits 8 pool1346 = false :=
  replay_node (cs := [pool1049,pool1063,pool1132,pool1142,pool1227,pool1248]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead1049, dead1063, dead1132, dead1142, dead1227, dead1248])

def pool1347 : List FTab := [63,4032,258048,266305,532610,1065220,2130440,4260880,16581648]

set_option maxHeartbeats 0 in
theorem dead1347 : fits 8 pool1347 = false :=
  replay_node (cs := [pool1056,pool1064,pool1133,pool1143,pool1228,pool1249]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead1056, dead1064, dead1133, dead1143, dead1228, dead1249])

def pool1348 : List FTab := [63,4032,258048,266305,532610,1065220,2130440,4260880,16648224]

set_option maxHeartbeats 0 in
theorem dead1348 : fits 8 pool1348 = false :=
  replay_node (cs := [pool1066,pool1134,pool1144,pool1229]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead1066, dead1134, dead1144, dead1229])

def pool1349 : List FTab := [63,4032,258048,266305,532610,1065220,2130440,4260927,16515072]

set_option maxHeartbeats 0 in
theorem dead1349 : fits 8 pool1349 = false :=
  replay_node (cs := [pool1048,pool1057,pool1067,pool1088,pool1135,pool1145,pool1181,pool1230,pool1250,pool1312,pool1313,pool1316,pool1320,pool1328]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead1048, dead1057, dead1067, dead1088, dead1135, dead1145, dead1181, dead1230, dead1250, dead1312, dead1313, dead1316, dead1320, dead1328])

def pool1350 : List FTab := [63,4032,258048,266305,532610,1065220,2130440,4453392,16515072]

set_option maxHeartbeats 0 in
theorem dead1350 : fits 8 pool1350 = false :=
  replay_node (cs := [pool1043,pool1059,pool1068,pool1089,pool1146,pool1182,pool1231,pool1251]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead1043, dead1059, dead1068, dead1089, dead1146, dead1182, dead1231, dead1251])

def pool1351 : List FTab := [63,4032,258048,266305,532610,1065220,2130440,4793490,16515072]

set_option maxHeartbeats 0 in
theorem dead1351 : fits 8 pool1351 = false :=
  replay_node (cs := [pool1060,pool1069,pool1090,pool1110,pool1136,pool1147,pool1183,pool1232,pool1252]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead1060, dead1069, dead1090, dead1110, dead1136, dead1147, dead1183, dead1232, dead1252])

def pool1352 : List FTab := [63,4032,258048,266305,532610,1065220,2130440,6391320,16515072]

set_option maxHeartbeats 0 in
theorem dead1352 : fits 8 pool1352 = false :=
  replay_node (cs := [pool1049,pool1063,pool1091,pool1137,pool1148,pool1185,pool1233,pool1253]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead1049, dead1063, dead1091, dead1137, dead1148, dead1185, dead1233, dead1253])

def pool1353 : List FTab := [63,4032,258048,266305,532610,1065220,2130440,8521760,16581648]

set_option maxHeartbeats 0 in
theorem dead1353 : fits 8 pool1353 = false :=
  replay_node (cs := [pool1070,pool1138,pool1150,pool1254]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead1070, dead1138, dead1150, dead1254])

def pool1354 : List FTab := [63,4032,258048,266305,532610,1065220,2130440,16515072,16581648]

set_option maxHeartbeats 0 in
theorem dead1354 : fits 8 pool1354 = false :=
  replay_node (cs := [pool1071,pool1072,pool1092,pool1151,pool1186,pool1255]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead1071, dead1072, dead1092, dead1151, dead1186, dead1255])

def pool1355 : List FTab := [63,4032,258048,266305,532610,1065220,2130440,16581648]

set_option maxHeartbeats 0 in
theorem dead1355 : fits 8 pool1355 = false :=
  replay_node (cs := [pool1027,pool1040,pool1048,pool1049,pool1050,pool1052,pool1053,pool1074,pool1075,pool1077,pool1080,pool1083,pool1102,pool1111,pool1115,pool1119,pool1125,pool1129,pool1152,pool1210,pool1219,pool1256]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead1027, dead1040, dead1048, dead1049, dead1050, dead1052, dead1053, dead1074, dead1075, dead1077, dead1080, dead1083, dead1102, dead1111, dead1115, dead1119, dead1125, dead1129, dead1152, dead1210, dead1219, dead1256])

def pool1356 : List FTab := [63,4032,258048,266305,532610,1065220,2130440,16581648,16777215]

set_option maxHeartbeats 0 in
theorem dead1356 : fits 8 pool1356 = false :=
  replay_node (cs := [pool1076,pool1153,pool1257]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead1076, dead1153, dead1257])

def pool1357 : List FTab := [63,4032,258048,266305,532610,1065220,2130495,4260880,16515072]

set_option maxHeartbeats 0 in
theorem dead1357 : fits 8 pool1357 = false :=
  replay_node (cs := [pool1050,pool1055,pool1067,pool1093,pool1139,pool1154,pool1187,pool1234,pool1258,pool1312,pool1314,pool1317,pool1321,pool1329]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead1050, dead1055, dead1067, dead1093, dead1139, dead1154, dead1187, dead1234, dead1258, dead1312, dead1314, dead1317, dead1321, dead1329])

def pool1358 : List FTab := [63,4032,258048,266305,532610,1065220,2355720,4260880,16515072]

set_option maxHeartbeats 0 in
theorem dead1358 : fits 8 pool1358 = false :=
  replay_node (cs := [pool1044,pool1052,pool1068,pool1094,pool1146,pool1188,pool1235,pool1259]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead1044, dead1052, dead1068, dead1094, dead1146, dead1188, dead1235, dead1259])

def pool1359 : List FTab := [63,4032,258048,266305,532610,1065220,2663050,4260880,16515072]

set_option maxHeartbeats 0 in
theorem dead1359 : fits 8 pool1359 = false :=
  replay_node (cs := [pool1053,pool1069,pool1095,pool1110,pool1155,pool1156,pool1189,pool1236,pool1260]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead1053, dead1069, dead1095, dead1110, dead1155, dead1156, dead1189, dead1236, dead1260])

def pool1360 : List FTab := [63,4032,258048,266305,532610,1065220,4260880,6391320,16515072]

set_option maxHeartbeats 0 in
theorem dead1360 : fits 8 pool1360 = false :=
  replay_node (cs := [pool1056,pool1064,pool1096,pool1158,pool1160,pool1191,pool1237,pool1261]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead1056, dead1064, dead1096, dead1158, dead1160, dead1191, dead1237, dead1261])

def pool1361 : List FTab := [63,4032,258048,266305,532610,1065220,4260880,8521760,16548360]

set_option maxHeartbeats 0 in
theorem dead1361 : fits 8 pool1361 = false :=
  replay_node (cs := [pool1070,pool1159,pool1162,pool1262]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead1070, dead1159, dead1162, dead1262])

def pool1362 : List FTab := [63,4032,258048,266305,532610,1065220,4260880,16515072,16548360]

set_option maxHeartbeats 0 in
theorem dead1362 : fits 8 pool1362 = false :=
  replay_node (cs := [pool1071,pool1072,pool1097,pool1163,pool1192,pool1263]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead1071, dead1072, dead1097, dead1163, dead1192, dead1263])

def pool1363 : List FTab := [63,4032,258048,266305,532610,1065220,4260880,16548360]

set_option maxHeartbeats 0 in
theorem dead1363 : fits 8 pool1363 = false :=
  replay_node (cs := [pool1033,pool1041,pool1055,pool1056,pool1057,pool1059,pool1060,pool1073,pool1075,pool1078,pool1081,pool1084,pool1103,pool1112,pool1116,pool1120,pool1126,pool1157,pool1164,pool1211,pool1220,pool1264]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead1033, dead1041, dead1055, dead1056, dead1057, dead1059, dead1060, dead1073, dead1075, dead1078, dead1081, dead1084, dead1103, dead1112, dead1116, dead1120, dead1126, dead1157, dead1164, dead1211, dead1220, dead1264])

def pool1364 : List FTab := [63,4032,258048,266305,532610,1065220,4260880,16548360,16777215]

set_option maxHeartbeats 0 in
theorem dead1364 : fits 8 pool1364 = false :=
  replay_node (cs := [pool1076,pool1165,pool1265]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead1076, dead1165, dead1265])

def pool1365 : List FTab := [63,4032,258048,266305,532610,1065220,6391320,8521760,16515072]

set_option maxHeartbeats 0 in
theorem dead1365 : fits 8 pool1365 = false :=
  replay_node (cs := [pool1066,pool1070,pool1098,pool1167,pool1168,pool1193,pool1224,pool1238,pool1266]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead1066, dead1070, dead1098, dead1167, dead1168, dead1193, dead1224, dead1238, dead1266])

def pool1366 : List FTab := [63,4032,258048,266305,532610,1065220,6391320,16515072]

set_option maxHeartbeats 0 in
theorem dead1366 : fits 8 pool1366 = false :=
  replay_node (cs := [pool1039,pool1042,pool1061,pool1062,pool1065,pool1067,pool1068,pool1069,pool1071,pool1075,pool1079,pool1082,pool1085,pool1099,pool1100,pool1104,pool1108,pool1113,pool1117,pool1121,pool1127,pool1166,pool1169,pool1194,pool1212,pool1221,pool1223,pool1239,pool1267]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead1039, dead1042, dead1061, dead1062, dead1065, dead1067, dead1068, dead1069, dead1071, dead1075, dead1079, dead1082, dead1085, dead1099, dead1100, dead1104, dead1108, dead1113, dead1117, dead1121, dead1127, dead1166, dead1169, dead1194, dead1212, dead1221, dead1223, dead1239, dead1267])

def pool1367 : List FTab := [63,4032,258048,266305,532610,1065220,6391320,16515072,16777215]

set_option maxHeartbeats 0 in
theorem dead1367 : fits 8 pool1367 = false :=
  replay_node (cs := [pool1076,pool1101,pool1170,pool1195,pool1240,pool1268]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead1076, dead1101, dead1170, dead1195, dead1240, dead1268])

def pool1368 : List FTab := [63,4032,258048,266305,532610,1065279,2130440,4260880,16515072]

set_option maxHeartbeats 0 in
theorem dead1368 : fits 8 pool1368 = false :=
  replay_node (cs := [pool1077,pool1078,pool1079,pool1087,pool1171,pool1172,pool1196,pool1241,pool1269,pool1313,pool1314,pool1318,pool1322,pool1325]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead1077, dead1078, dead1079, dead1087, dead1171, dead1172, dead1196, dead1241, dead1269, dead1313, dead1314, dead1318, dead1322, dead1325])

def pool1369 : List FTab := [63,4032,258048,266305,532610,1068996,2130440,4260880,16515072]

set_option maxHeartbeats 0 in
theorem dead1369 : fits 8 pool1369 = false :=
  replay_node (cs := [pool1031,pool1037,pool1080,pool1081,pool1082,pool1173,pool1174,pool1197,pool1270]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead1031, dead1037, dead1080, dead1081, dead1082, dead1173, dead1174, dead1197, dead1270])

def pool1370 : List FTab := [63,4032,258048,266305,532610,1331525,2130440,4260880,16515072]

set_option maxHeartbeats 0 in
theorem dead1370 : fits 8 pool1370 = false :=
  replay_node (cs := [pool1046,pool1083,pool1084,pool1085,pool1175,pool1176,pool1198,pool1242,pool1271]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead1046, dead1083, dead1084, dead1085, dead1175, dead1176, dead1198, dead1242, dead1271])

def pool1371 : List FTab := [63,4032,258048,266305,532610,2130440,4260880,8521760,16531716]

set_option maxHeartbeats 0 in
theorem dead1371 : fits 8 pool1371 = false :=
  replay_node (cs := [pool1098,pool1199,pool1243]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead1098, dead1199, dead1243])

def pool1372 : List FTab := [63,4032,258048,266305,532610,2130440,4260880,16515072,16531716]

set_option maxHeartbeats 0 in
theorem dead1372 : fits 8 pool1372 = false :=
  replay_node (cs := [pool1092,pool1097,pool1099,pool1200,pool1273]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead1092, dead1097, dead1099, dead1200, dead1273])

def pool1373 : List FTab := [63,4032,258048,266305,532610,2130440,4260880,16531716]

set_option maxHeartbeats 0 in
theorem dead1373 : fits 8 pool1373 = false :=
  replay_node (cs := [pool1028,pool1034,pool1087,pool1088,pool1089,pool1090,pool1091,pool1093,pool1094,pool1095,pool1096,pool1100,pool1105,pool1109,pool1114,pool1122,pool1128,pool1201,pool1213,pool1222]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead1028, dead1034, dead1087, dead1088, dead1089, dead1090, dead1091, dead1093, dead1094, dead1095, dead1096, dead1100, dead1105, dead1109, dead1114, dead1122, dead1128, dead1201, dead1213, dead1222])

def pool1374 : List FTab := [63,4032,258048,266305,532610,2130440,4260880,16531716,16777215]

set_option maxHeartbeats 0 in
theorem dead1374 : fits 8 pool1374 = false :=
  replay_node (cs := [pool1101,pool1202]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead1101, dead1202])

def pool1375 : List FTab := [63,4032,258048,266305,532671,1065220,2130440,4260880,16515072]

set_option maxHeartbeats 0 in
theorem dead1375 : fits 8 pool1375 = false :=
  replay_node (cs := [pool1102,pool1103,pool1104,pool1105,pool1177,pool1178,pool1203,pool1244,pool1274,pool1315,pool1316,pool1317,pool1318,pool1323,pool1330]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead1102, dead1103, dead1104, dead1105, dead1177, dead1178, dead1203, dead1244, dead1274, dead1315, dead1316, dead1317, dead1318, dead1323, dead1330])

def pool1376 : List FTab := [63,4032,258048,266305,782466,1065220,2130440,4260880,16515072]

set_option maxHeartbeats 0 in
theorem dead1376 : fits 8 pool1376 = false :=
  replay_node (cs := [pool1045,pool1108,pool1109,pool1182,pool1188,pool1245,pool1275]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead1045, dead1108, dead1109, dead1182, dead1188, dead1245, dead1275])

def pool1377 : List FTab := [63,4032,258048,266367,532610,1065220,2130440,4260880,16515072]

set_option maxHeartbeats 0 in
theorem dead1377 : fits 8 pool1377 = false :=
  replay_node (cs := [pool1111,pool1112,pool1113,pool1114,pool1204,pool1205,pool1206,pool1246,pool1276,pool1319,pool1320,pool1321,pool1322,pool1323,pool1326]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead1111, dead1112, dead1113, dead1114, dead1204, dead1205, dead1206, dead1246, dead1276, dead1319, dead1320, dead1321, dead1322, dead1323, dead1326])

def pool1378 : List FTab := [63,4032,258048,270273,532610,1065220,2130440,4260880,16515072]

set_option maxHeartbeats 0 in
theorem dead1378 : fits 8 pool1378 = false :=
  replay_node (cs := [pool1032,pool1038,pool1115,pool1116,pool1117,pool1207,pool1208,pool1209,pool1270]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead1032, dead1038, dead1115, dead1116, dead1117, dead1207, dead1208, dead1209, dead1270])

def pool1379 : List FTab := [63,4032,258111,266305,532610,1065220,2130440,4260880,16515072]

set_option maxHeartbeats 0 in
theorem dead1379 : fits 8 pool1379 = false :=
  replay_node (cs := [pool1119,pool1120,pool1121,pool1122,pool1135,pool1154,pool1203,pool1277,pool1278,pool1324,pool1325,pool1326,pool1331]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead1119, dead1120, dead1121, dead1122, dead1135, dead1154, dead1203, dead1277, dead1278, dead1324, dead1325, dead1326, dead1331])

def pool1380 : List FTab := [63,4032,266305,532610,782466,1065220,2130440,4260880,16515072]

set_option maxHeartbeats 0 in
theorem dead1380 : fits 8 pool1380 = false :=
  replay_node (cs := [pool1125,pool1126,pool1127,pool1128,pool1136,pool1156,pool1183,pool1189,pool1282,pool1297]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead1125, dead1126, dead1127, dead1128, dead1136, dead1156, dead1183, dead1189, dead1282, dead1297])

def pool1381 : List FTab := [63,4032,266305,532610,1065220,2130440,2355720,4260880,16515072]

set_option maxHeartbeats 0 in
theorem dead1381 : fits 8 pool1381 = false :=
  replay_node (cs := [pool1129,pool1137,pool1142,pool1148,pool1285,pool1298]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead1129, dead1137, dead1142, dead1148, dead1285, dead1298])

def pool1382 : List FTab := [63,4032,266305,532610,1065220,2130440,4260880,4453392,16515072]

set_option maxHeartbeats 0 in
theorem dead1382 : fits 8 pool1382 = false :=
  replay_node (cs := [pool1133,pool1157,pool1158,pool1160,pool1286,pool1299]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead1133, dead1157, dead1158, dead1160, dead1286, dead1299])

def pool1383 : List FTab := [63,4032,266305,532610,1065220,2130440,4260880,8648736,16515072]

set_option maxHeartbeats 0 in
theorem dead1383 : fits 8 pool1383 = false :=
  replay_node (cs := [pool1138,pool1159,pool1167]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead1138, dead1159, dead1167])

def pool1384 : List FTab := [63,4032,266305,532610,1065220,2130440,4453392,8521760,16515072]

set_option maxHeartbeats 0 in
theorem dead1384 : fits 8 pool1384 = false :=
  replay_node (cs := [pool1134,pool1162,pool1168,pool1287,pool1300]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead1134, dead1162, dead1168, dead1287, dead1300])

def pool1385 : List FTab := [63,4032,266305,532610,1065220,2130440,4453392,16515072]

set_option maxHeartbeats 0 in
theorem dead1385 : fits 8 pool1385 = false :=
  replay_node (cs := [pool1029,pool1043,pool1130,pool1131,pool1132,pool1135,pool1136,pool1137,pool1139,pool1155,pool1161,pool1163,pool1164,pool1169,pool1171,pool1173,pool1175,pool1177,pool1204,pool1207,pool1214,pool1279,pool1283,pool1288,pool1301]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead1029, dead1043, dead1130, dead1131, dead1132, dead1135, dead1136, dead1137, dead1139, dead1155, dead1161, dead1163, dead1164, dead1169, dead1171, dead1173, dead1175, dead1177, dead1204, dead1207, dead1214, dead1279, dead1283, dead1288, dead1301])

def pool1386 : List FTab := [63,4032,266305,532610,1065220,2130440,4453392,16515072,16777215]

set_option maxHeartbeats 0 in
theorem dead1386 : fits 8 pool1386 = false :=
  replay_node (cs := [pool1165,pool1170,pool1289,pool1302]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead1165, dead1170, dead1289, dead1302])

def pool1387 : List FTab := [63,4032,266305,532610,1065220,2355720,4260880,8521760,16515072]

set_option maxHeartbeats 0 in
theorem dead1387 : fits 8 pool1387 = false :=
  replay_node (cs := [pool1144,pool1150,pool1168,pool1290,pool1303]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead1144, dead1150, dead1168, dead1290, dead1303])

def pool1388 : List FTab := [63,4032,266305,532610,1065220,2355720,4260880,16515072]

set_option maxHeartbeats 0 in
theorem dead1388 : fits 8 pool1388 = false :=
  replay_node (cs := [pool1035,pool1044,pool1140,pool1141,pool1143,pool1145,pool1147,pool1149,pool1151,pool1152,pool1154,pool1156,pool1158,pool1169,pool1172,pool1174,pool1176,pool1178,pool1205,pool1208,pool1215,pool1280,pool1284,pool1291,pool1304]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead1035, dead1044, dead1140, dead1141, dead1143, dead1145, dead1147, dead1149, dead1151, dead1152, dead1154, dead1156, dead1158, dead1169, dead1172, dead1174, dead1176, dead1178, dead1205, dead1208, dead1215, dead1280, dead1284, dead1291, dead1304])

def pool1389 : List FTab := [63,4032,266305,532610,1065220,2355720,4260880,16515072,16777215]

set_option maxHeartbeats 0 in
theorem dead1389 : fits 8 pool1389 = false :=
  replay_node (cs := [pool1153,pool1170,pool1292,pool1305]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead1153, dead1170, dead1292, dead1305])

def pool1390 : List FTab := [63,4032,266305,782466,1065220,2130440,4260880,8521760,16515072]

set_option maxHeartbeats 0 in
theorem dead1390 : fits 8 pool1390 = false :=
  replay_node (cs := [pool1193,pool1199,pool1294,pool1306]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead1193, dead1199, dead1294, dead1306])

def pool1391 : List FTab := [63,4032,266305,782466,1065220,2130440,4260880,16515072]

set_option maxHeartbeats 0 in
theorem dead1391 : fits 8 pool1391 = false :=
  replay_node (cs := [pool1030,pool1036,pool1045,pool1179,pool1180,pool1181,pool1184,pool1185,pool1186,pool1187,pool1190,pool1191,pool1192,pool1194,pool1196,pool1197,pool1198,pool1200,pool1201,pool1203,pool1206,pool1209,pool1216,pool1281,pool1293,pool1295,pool1307]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead1030, dead1036, dead1045, dead1179, dead1180, dead1181, dead1184, dead1185, dead1186, dead1187, dead1190, dead1191, dead1192, dead1194, dead1196, dead1197, dead1198, dead1200, dead1201, dead1203, dead1206, dead1209, dead1216, dead1281, dead1293, dead1295, dead1307])

def pool1392 : List FTab := [63,4032,266305,782466,1065220,2130440,4260880,16515072,16777215]

set_option maxHeartbeats 0 in
theorem dead1392 : fits 8 pool1392 = false :=
  replay_node (cs := [pool1195,pool1202,pool1296,pool1308]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead1195, dead1202, dead1296, dead1308])

def pool1393 : List FTab := [63,4095,258048,266305,532610,1065220,2130440,4260880,16515072]

set_option maxHeartbeats 0 in
theorem dead1393 : fits 8 pool1393 = false :=
  replay_node (cs := [pool1210,pool1211,pool1212,pool1213,pool1214,pool1215,pool1216,pool1241,pool1276,pool1327,pool1328,pool1329,pool1330,pool1331]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead1210, dead1211, dead1212, dead1213, dead1214, dead1215, dead1216, dead1241, dead1276, dead1327, dead1328, dead1329, dead1330, dead1331])

def pool1394 : List FTab := [63,258048,266305,270273,532610,1065220,2130440,4260880,16515072]

set_option maxHeartbeats 0 in
theorem dead1394 : fits 8 pool1394 = false :=
  replay_node (cs := [pool1219,pool1220,pool1221,pool1222,pool1242,pool1271,pool1279,pool1280,pool1281]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead1219, dead1220, dead1221, dead1222, dead1242, dead1271, dead1279, dead1280, dead1281])

def pool1395 : List FTab := [63,258048,266305,532610,1065220,1068996,2130440,4260880,16515072]

set_option maxHeartbeats 0 in
theorem dead1395 : fits 8 pool1395 = false :=
  replay_node (cs := [pool1223,pool1226,pool1283,pool1284,pool1293]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead1223, dead1226, dead1283, dead1284, dead1293])

def pool1396 : List FTab := [63,258048,266305,532610,1065220,2130440,4260880,8523744,16515072]

set_option maxHeartbeats 0 in
theorem dead1396 : fits 8 pool1396 = false :=
  replay_node (cs := [pool1224,pool1243]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead1224, dead1243])

def pool1397 : List FTab := [63,258048,266305,532610,1068996,2130440,4260880,8521760,16515072]

set_option maxHeartbeats 0 in
theorem dead1397 : fits 8 pool1397 = false :=
  replay_node (cs := [pool1229,pool1238,pool1287,pool1290,pool1294]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead1229, dead1238, dead1287, dead1290, dead1294])

def pool1398 : List FTab := [63,258048,266305,532610,1068996,2130440,4260880,16515072]

set_option maxHeartbeats 0 in
theorem dead1398 : fits 8 pool1398 = false :=
  replay_node (cs := [pool1031,pool1037,pool1225,pool1227,pool1228,pool1230,pool1231,pool1232,pool1233,pool1234,pool1235,pool1236,pool1237,pool1239,pool1241,pool1242,pool1244,pool1245,pool1246,pool1277,pool1282,pool1285,pool1286,pool1288,pool1291,pool1295]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead1031, dead1037, dead1225, dead1227, dead1228, dead1230, dead1231, dead1232, dead1233, dead1234, dead1235, dead1236, dead1237, dead1239, dead1241, dead1242, dead1244, dead1245, dead1246, dead1277, dead1282, dead1285, dead1286, dead1288, dead1291, dead1295])

def pool1399 : List FTab := [63,258048,266305,532610,1068996,2130440,4260880,16515072,16777215]

set_option maxHeartbeats 0 in
theorem dead1399 : fits 8 pool1399 = false :=
  replay_node (cs := [pool1240,pool1289,pool1292,pool1296]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead1240, dead1289, dead1292, dead1296])

def pool1400 : List FTab := [63,258048,270273,532610,1065220,2130440,4260880,8521760,16515072]

set_option maxHeartbeats 0 in
theorem dead1400 : fits 8 pool1400 = false :=
  replay_node (cs := [pool1254,pool1262,pool1266,pool1300,pool1303,pool1306]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead1254, dead1262, dead1266, dead1300, dead1303, dead1306])

def pool1401 : List FTab := [63,258048,270273,532610,1065220,2130440,4260880,16515072]

set_option maxHeartbeats 0 in
theorem dead1401 : fits 8 pool1401 = false :=
  replay_node (cs := [pool1032,pool1038,pool1217,pool1247,pool1248,pool1249,pool1250,pool1251,pool1252,pool1253,pool1255,pool1256,pool1258,pool1259,pool1260,pool1261,pool1263,pool1264,pool1267,pool1269,pool1272,pool1273,pool1274,pool1275,pool1276,pool1278,pool1297,pool1298,pool1299,pool1301,pool1304,pool1307]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead1032, dead1038, dead1217, dead1247, dead1248, dead1249, dead1250, dead1251, dead1252, dead1253, dead1255, dead1256, dead1258, dead1259, dead1260, dead1261, dead1263, dead1264, dead1267, dead1269, dead1272, dead1273, dead1274, dead1275, dead1276, dead1278, dead1297, dead1298, dead1299, dead1301, dead1304, dead1307])

def pool1402 : List FTab := [63,258048,270273,532610,1065220,2130440,4260880,16515072,16777215]

set_option maxHeartbeats 0 in
theorem dead1402 : fits 8 pool1402 = false :=
  replay_node (cs := [pool1257,pool1265,pool1268,pool1302,pool1305,pool1308]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead1257, dead1265, dead1268, dead1302, dead1305, dead1308])

def pool1403 : List FTab := [0,63,4032,258048,266305,532610,1065220,2130440,4260880,16515072]

set_option maxHeartbeats 0 in
theorem dead1403 : fits 9 pool1403 = false :=
  replay_node (cs := [pool1332,pool1333,pool1334,pool1335,pool1336,pool1337,pool1338,pool1339,pool1340]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead1332, dead1333, dead1334, dead1335, dead1336, dead1337, dead1338, dead1339, dead1340])

def pool1404 : List FTab := [63,4032,258048,266305,532610,1065220,2130440,4260880,8521760,16515072]

set_option maxHeartbeats 0 in
theorem dead1404 : fits 9 pool1404 = false :=
  replay_node (cs := [pool1348,pool1353,pool1361,pool1365,pool1371,pool1383,pool1384,pool1387,pool1390,pool1396,pool1397,pool1400]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead1348, dead1353, dead1361, dead1365, dead1371, dead1383, dead1384, dead1387, dead1390, dead1396, dead1397, dead1400])

def pool1405 : List FTab := [63,4032,258048,266305,532610,1065220,2130440,4260880,16515072]

set_option maxHeartbeats 0 in
theorem dead1405 : fits 9 pool1405 = false :=
  replay_node (cs := [pool1341,pool1342,pool1343,pool1344,pool1345,pool1346,pool1347,pool1349,pool1350,pool1351,pool1352,pool1354,pool1355,pool1357,pool1358,pool1359,pool1360,pool1362,pool1363,pool1366,pool1368,pool1369,pool1370,pool1372,pool1373,pool1375,pool1376,pool1377,pool1378,pool1379,pool1380,pool1381,pool1382,pool1385,pool1388,pool1391,pool1393,pool1394,pool1395,pool1398,pool1401]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead1341, dead1342, dead1343, dead1344, dead1345, dead1346, dead1347, dead1349, dead1350, dead1351, dead1352, dead1354, dead1355, dead1357, dead1358, dead1359, dead1360, dead1362, dead1363, dead1366, dead1368, dead1369, dead1370, dead1372, dead1373, dead1375, dead1376, dead1377, dead1378, dead1379, dead1380, dead1381, dead1382, dead1385, dead1388, dead1391, dead1393, dead1394, dead1395, dead1398, dead1401])

def pool1406 : List FTab := [63,4032,258048,266305,532610,1065220,2130440,4260880,16515072,16777215]

set_option maxHeartbeats 0 in
theorem dead1406 : fits 9 pool1406 = false :=
  replay_node (cs := [pool1356,pool1364,pool1367,pool1374,pool1386,pool1389,pool1392,pool1399,pool1402]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead1356, dead1364, dead1367, dead1374, dead1386, dead1389, dead1392, dead1399, dead1402])

theorem certRootsDead : ∀ xs ∈ rootLists, fits 9 xs = false := by
  change ∀ xs ∈ [pool1403,pool1404,pool1405,pool1406], fits 9 xs = false
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies,
    implies_true, and_true, dead1403, dead1404, dead1405, dead1406]

theorem obstruction : ¬ PEqualNP.Represents.RepSizeAtMost
    (fun (u : Fin 4) (v : Fin 6) => (808639 : Nat).testBit (6*u.val + v.val)) 9 := by
  intro h
  obtain ⟨A,sub,hl⟩ := exact_to_live h
  obtain ⟨xs,hxs,nd,he⟩ := possible_roots sub hl
  have hit := live_runs (fun _ _ h => live_fsep h)
    (fun _ _ _ _ _ _ hn ha hd hf hnxt => fstep_complete hn ha hd hf hnxt)
    9 9 xs (he ▸ hl) nd (by decide)
  exact Bool.noConfusion ((certRootsDead xs hxs).symm.trans hit)

end PEqualNP.Outside.L_meta_54295_not

theorem PEqualNP.Outside.L_meta_54295_not : ¬ (PEqualNP.Represents.RepSizeAtMost (fun (u : Fin 4) (v : Fin 6) => (808639 : ℕ).testBit (6 * u.val + v.val)) 9) :=
  PEqualNP.Outside.L_meta_54295_not.obstruction
