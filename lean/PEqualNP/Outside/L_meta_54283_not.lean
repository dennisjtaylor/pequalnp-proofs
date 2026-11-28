import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_54283_not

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
    (fun (u : Fin 4) (v : Fin 6) => (807615 : Nat).testBit (6*u.val + v.val)) 8) :
    ∃ n ≤ 8, path n pins 807615 := by
  obtain ⟨C, hmono, hsize, hrep⟩ := h
  refine ⟨C.gates.length, hsize, simulation C.gates pins C.output 807615 hmono ?_⟩
  intro k
  rw [pins_bits]
  exact (hrep (row k) (col k)).trans (by
    have aux : ∀ q : Fin 24,
        (807615 : Nat).testBit (6 * (row q).val + (col q).val) = outBit q 807615 := by decide
    exact aux k)

def live : Nat → Finset Table → Prop
  | 0, A => A = {807615}
  | k+1, A => live k A ∨ ∃ l r : Table, ∃ o : Bool, ∃ keep : Finset Table,
      A = insert l (insert r keep) ∧ l ≠ r ∧ con o l r ∉ A ∧ live k (insert (con o l r) keep)

def avail (s : List Table) : Finset Table := insert 0 (insert (BitVec.allOnes 24) s.toFinset)

theorem mem_avail {s : List Table} {x : Table} : x ∈ avail s ↔ legal s x := by
  simp [avail, legal, or_comm, or_assoc, or_left_comm]

theorem avail_snoc (s : List Table) (x : Table) : avail (s ++ [x]) = insert x (avail s) := by
  ext z
  simp [avail, or_assoc, or_left_comm, or_comm]

theorem backward_live (k : Nat) (s : List Table) (h : path k s 807615) :
    ∃ A ⊆ avail s, live k A := by
  induction k generalizing s with
  | zero => exact ⟨{807615}, Finset.singleton_subset_iff.mpr (mem_avail.mpr h), rfl⟩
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
  | zero => change A = {807615} at h; simp [h]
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
    (fun (u : Fin 4) (v : Fin 6) => (807615 : Nat).testBit (6*u.val + v.val)) 8) :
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

def ftarget : FTab := 807615
def fbase : List FTab :=
  [0, 16777215, 63, 4032, 258048, 16515072, 266305, 532610, 1065220,
    2130440, 4260880, 8521760]

def fgate (o : Bool) (a b : FTab) : FTab := if o then a ||| b else a &&& b

def fpos : List Nat := [0, 1, 2, 3, 4, 5, 7, 9, 12, 14, 18, 19]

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
    (hA : ∀ x ∈ A, outBit p x ≤ outBit q x) : outBit p 807615 ≤ outBit q 807615 := by
  induction k generalizing A with
  | zero =>
    change A = {807615} at h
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
    Separates A 807615 := by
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

theorem fsep_iff (xs : List Table) : fsep xs = true ↔ Separates xs.toFinset 807615 := by
  have pSpec : ∀ p : Fin 24, p.val ∈ fpos ↔ outBit p 807615 = true := by decide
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
    have h0 : xs.toFinset = {807615} := h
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
def rootLists : List (List Table) :=
  [[63,4032,258048,266305,532610,1065220,2130440,16515072],
   [0,63,4032,258048,266305,532610,1065220,2130440,16515072],
   [63,4032,258048,266305,532610,1065220,2130440,4260880,16515072],
   [63,4032,258048,266305,532610,1065220,2130440,8521760,16515072],
   [63,4032,258048,266305,532610,1065220,2130440,16515072,16777215]]

def witnesses : List (Table × Fin 24 × Fin 24) :=
  [(63,0,6),(4032,7,13),(258048,12,6),(16515072,18,6),
   (266305,12,13),(532610,7,6),(1065220,14,13),(2130440,9,6)]

theorem forced_root {A : Finset Table} (sub : A ⊆ avail pins) (hl : live 8 A) :
    mustList.toFinset ⊆ A := by
  have check : witnesses.all (fun v => outBit v.2.1 807615 && !outBit v.2.2 807615 &&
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

theorem five_roots {A : Finset Table} (sub : A ⊆ avail pins) (hl : live 8 A) :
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

def pool0 : List FTab := [20543,270273,532610,16548360]

set_option maxHeartbeats 0 in
theorem dead0 : fits 3 pool0 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool1 : List FTab := [21055,270273,532610,16515072]

set_option maxHeartbeats 0 in
theorem dead1 : fits 3 pool1 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool2 : List FTab := [17087,266305,782466,16515072]

set_option maxHeartbeats 0 in
theorem dead2 : fits 3 pool2 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool3 : List FTab := [703,266305,782466,16531716]

set_option maxHeartbeats 0 in
theorem dead3 : fits 3 pool3 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool4 : List FTab := [270335,782527,1065220,2130440,16515072]

set_option maxHeartbeats 0 in
theorem dead4 : fits 4 pool4 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool5 : List FTab := [270335,532610,1065220,2355775,16515072]

set_option maxHeartbeats 0 in
theorem dead5 : fits 4 pool5 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool6 : List FTab := [258111,270335,532610,1065220,16548360]

set_option maxHeartbeats 0 in
theorem dead6 : fits 4 pool6 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool7 : List FTab := [266305,782527,1069055,2130440,16515072]

set_option maxHeartbeats 0 in
theorem dead7 : fits 4 pool7 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool8 : List FTab := [4095,266305,782527,2130440,16531716]

set_option maxHeartbeats 0 in
theorem dead8 : fits 4 pool8 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool9 : List FTab := [266305,532610,1069055,2355775,16515072]

set_option maxHeartbeats 0 in
theorem dead9 : fits 4 pool9 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool10 : List FTab := [270335,532671,1065220,2355720,16515072]

set_option maxHeartbeats 0 in
theorem dead10 : fits 4 pool10 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool11 : List FTab := [258048,270335,532671,1065220,16548360]

set_option maxHeartbeats 0 in
theorem dead11 : fits 4 pool11 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool12 : List FTab := [270335,782466,1065220,2130495,16515072]

set_option maxHeartbeats 0 in
theorem dead12 : fits 4 pool12 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool13 : List FTab := [270335,782466,1065220,2130440,16515135]

set_option maxHeartbeats 0 in
theorem dead13 : fits 4 pool13 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool14 : List FTab := [258048,270335,532610,1065220,16548415]

set_option maxHeartbeats 0 in
theorem dead14 : fits 4 pool14 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool15 : List FTab := [270335,532610,1065220,2355720,16515135]

set_option maxHeartbeats 0 in
theorem dead15 : fits 4 pool15 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool16 : List FTab := [266305,532671,1069055,2355720,16515072]

set_option maxHeartbeats 0 in
theorem dead16 : fits 4 pool16 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool17 : List FTab := [266305,782466,1069055,2130495,16515072]

set_option maxHeartbeats 0 in
theorem dead17 : fits 4 pool17 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool18 : List FTab := [4095,266305,782466,2130495,16531716]

set_option maxHeartbeats 0 in
theorem dead18 : fits 4 pool18 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool19 : List FTab := [266367,782527,1068996,2130440,16515072]

set_option maxHeartbeats 0 in
theorem dead19 : fits 4 pool19 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool20 : List FTab := [4032,266367,782527,2130440,16531716]

set_option maxHeartbeats 0 in
theorem dead20 : fits 4 pool20 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool21 : List FTab := [266367,532610,1068996,2355775,16515072]

set_option maxHeartbeats 0 in
theorem dead21 : fits 4 pool21 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool22 : List FTab := [270273,782527,1065279,2130440,16515072]

set_option maxHeartbeats 0 in
theorem dead22 : fits 4 pool22 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool23 : List FTab := [270273,782527,1065220,2130440,16515135]

set_option maxHeartbeats 0 in
theorem dead23 : fits 4 pool23 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool24 : List FTab := [270273,532610,1065279,2355775,16515072]

set_option maxHeartbeats 0 in
theorem dead24 : fits 4 pool24 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool25 : List FTab := [258111,270273,532610,1065279,16548360]

set_option maxHeartbeats 0 in
theorem dead25 : fits 4 pool25 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool26 : List FTab := [4032,266305,782527,2130440,16531775]

set_option maxHeartbeats 0 in
theorem dead26 : fits 4 pool26 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool27 : List FTab := [266305,782527,1068996,2130440,16515135]

set_option maxHeartbeats 0 in
theorem dead27 : fits 4 pool27 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool28 : List FTab := [266367,532671,1068996,2355720,16515072]

set_option maxHeartbeats 0 in
theorem dead28 : fits 4 pool28 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool29 : List FTab := [4032,266367,782466,2130440,16531775]

set_option maxHeartbeats 0 in
theorem dead29 : fits 4 pool29 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool30 : List FTab := [266367,782466,1068996,2130495,16515072]

set_option maxHeartbeats 0 in
theorem dead30 : fits 4 pool30 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool31 : List FTab := [266367,782466,1068996,2130440,16515135]

set_option maxHeartbeats 0 in
theorem dead31 : fits 4 pool31 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool32 : List FTab := [4032,266367,782466,2130495,16531716]

set_option maxHeartbeats 0 in
theorem dead32 : fits 4 pool32 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool33 : List FTab := [266367,532610,1068996,2355720,16515135]

set_option maxHeartbeats 0 in
theorem dead33 : fits 4 pool33 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool34 : List FTab := [270273,532671,1065279,2355720,16515072]

set_option maxHeartbeats 0 in
theorem dead34 : fits 4 pool34 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool35 : List FTab := [258048,270273,532671,1065279,16548360]

set_option maxHeartbeats 0 in
theorem dead35 : fits 4 pool35 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool36 : List FTab := [258048,270273,532671,1065220,16548415]

set_option maxHeartbeats 0 in
theorem dead36 : fits 4 pool36 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool37 : List FTab := [270273,532671,1065220,2355720,16515135]

set_option maxHeartbeats 0 in
theorem dead37 : fits 4 pool37 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool38 : List FTab := [270273,782466,1065279,2130495,16515072]

set_option maxHeartbeats 0 in
theorem dead38 : fits 4 pool38 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool39 : List FTab := [16447,270273,782466,2130440,16515072]

set_option maxHeartbeats 0 in
theorem dead39 : fits 4 pool39 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool40 : List FTab := [63,286657,782466,2130440,16515072]

set_option maxHeartbeats 0 in
theorem dead40 : fits 4 pool40 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool41 : List FTab := [63,270273,782466,2130440,16531456]

set_option maxHeartbeats 0 in
theorem dead41 : fits 4 pool41 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool42 : List FTab := [575,270273,782466,1065220,16515072]

set_option maxHeartbeats 0 in
theorem dead42 : fits 4 pool42 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool43 : List FTab := [63,270273,782978,1065220,16515072]

set_option maxHeartbeats 0 in
theorem dead43 : fits 4 pool43 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool44 : List FTab := [63,270273,782466,1065220,16515584]

set_option maxHeartbeats 0 in
theorem dead44 : fits 4 pool44 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool45 : List FTab := [63,270273,782466,16531716,16548360]

set_option maxHeartbeats 0 in
theorem dead45 : fits 4 pool45 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool46 : List FTab := [16447,270273,532610,2355720,16515072]

set_option maxHeartbeats 0 in
theorem dead46 : fits 4 pool46 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool47 : List FTab := [16447,258048,270273,532610,16548360]

set_option maxHeartbeats 0 in
theorem dead47 : fits 4 pool47 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool48 : List FTab := [63,286657,532610,2355720,16515072]

set_option maxHeartbeats 0 in
theorem dead48 : fits 4 pool48 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool49 : List FTab := [63,258048,286657,532610,16548360]

set_option maxHeartbeats 0 in
theorem dead49 : fits 4 pool49 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool50 : List FTab := [20543,270273,532610,2130440,16515072]

set_option maxHeartbeats 0 in
theorem dead50 : fits 4 pool50 = false :=
  replay_node (cs := [pool0]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead0])

def pool51 : List FTab := [63,20480,270273,532610,16548360]

set_option maxHeartbeats 0 in
theorem dead51 : fits 4 pool51 = false :=
  replay_node (cs := [pool0]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead0])

def pool52 : List FTab := [63,20992,270273,532610,16515072]

set_option maxHeartbeats 0 in
theorem dead52 : fits 4 pool52 = false :=
  replay_node (cs := [pool1]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead1])

def pool53 : List FTab := [266305,532671,1068996,2355720,16515135]

set_option maxHeartbeats 0 in
theorem dead53 : fits 4 pool53 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool54 : List FTab := [63,17024,266305,782466,16515072]

set_option maxHeartbeats 0 in
theorem dead54 : fits 4 pool54 = false :=
  replay_node (cs := [pool2]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead2])

def pool55 : List FTab := [575,266305,782466,1068996,16515072]

set_option maxHeartbeats 0 in
theorem dead55 : fits 4 pool55 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool56 : List FTab := [63,266305,782978,1068996,16515072]

set_option maxHeartbeats 0 in
theorem dead56 : fits 4 pool56 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool57 : List FTab := [575,4032,266305,782466,16531716]

set_option maxHeartbeats 0 in
theorem dead57 : fits 4 pool57 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool58 : List FTab := [63,4032,266305,782978,16531716]

set_option maxHeartbeats 0 in
theorem dead58 : fits 4 pool58 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool59 : List FTab := [703,266305,782466,1065220,16515072]

set_option maxHeartbeats 0 in
theorem dead59 : fits 4 pool59 = false :=
  replay_node (cs := [pool3]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead3])

def pool60 : List FTab := [63,640,266305,782466,16531716]

set_option maxHeartbeats 0 in
theorem dead60 : fits 4 pool60 = false :=
  replay_node (cs := [pool3]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead3])

def pool61 : List FTab := [4032,20543,266305,532610,16548360]

set_option maxHeartbeats 0 in
theorem dead61 : fits 4 pool61 = false :=
  replay_node (cs := [pool0]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead0])

def pool62 : List FTab := [703,258048,266305,532610,16531716]

set_option maxHeartbeats 0 in
theorem dead62 : fits 4 pool62 = false :=
  replay_node (cs := [pool3]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead3])

def pool63 : List FTab := [258111,270335,532610,1065220,2130440,16515072]

set_option maxHeartbeats 0 in
theorem dead63 : fits 5 pool63 = false :=
  replay_node (cs := [pool4,pool5,pool6]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead4, dead5, dead6])

def pool64 : List FTab := [4095,266305,782527,1065220,2130440,16515072]

set_option maxHeartbeats 0 in
theorem dead64 : fits 5 pool64 = false :=
  replay_node (cs := [pool4,pool7,pool8]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead4, dead7, dead8])

def pool65 : List FTab := [258111,266305,532610,1069055,2130440,16515072]

set_option maxHeartbeats 0 in
theorem dead65 : fits 5 pool65 = false :=
  replay_node (cs := [pool7,pool9]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead7, dead9])

def pool66 : List FTab := [4095,266305,532610,1065220,2355775,16515072]

set_option maxHeartbeats 0 in
theorem dead66 : fits 5 pool66 = false :=
  replay_node (cs := [pool5,pool9]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead5, dead9])

def pool67 : List FTab := [4095,258111,266305,532610,2130440,16531716]

set_option maxHeartbeats 0 in
theorem dead67 : fits 5 pool67 = false :=
  replay_node (cs := [pool8]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead8])

def pool68 : List FTab := [4095,258111,266305,532610,1065220,16548360]

set_option maxHeartbeats 0 in
theorem dead68 : fits 5 pool68 = false :=
  replay_node (cs := [pool6]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead6])

def pool69 : List FTab := [258048,270335,532671,1065220,2130440,16515072]

set_option maxHeartbeats 0 in
theorem dead69 : fits 5 pool69 = false :=
  replay_node (cs := [pool4,pool10,pool11]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead4, dead10, dead11])

def pool70 : List FTab := [63,270335,782466,1065220,2130440,16515072]

set_option maxHeartbeats 0 in
theorem dead70 : fits 5 pool70 = false :=
  replay_node (cs := [pool4,pool12,pool13]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead4, dead12, dead13])

def pool71 : List FTab := [258048,270335,532610,1065220,2130495,16515072]

set_option maxHeartbeats 0 in
theorem dead71 : fits 5 pool71 = false :=
  replay_node (cs := [pool12,pool5,pool14]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead12, dead5, dead14])

def pool72 : List FTab := [63,270335,532610,1065220,2355720,16515072]

set_option maxHeartbeats 0 in
theorem dead72 : fits 5 pool72 = false :=
  replay_node (cs := [pool10,pool5,pool15]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead10, dead5, dead15])

def pool73 : List FTab := [258048,270335,532610,1065220,2130440,16515135]

set_option maxHeartbeats 0 in
theorem dead73 : fits 5 pool73 = false :=
  replay_node (cs := [pool13,pool15,pool14]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead13, dead15, dead14])

def pool74 : List FTab := [63,258048,270335,532610,1065220,16548360]

set_option maxHeartbeats 0 in
theorem dead74 : fits 5 pool74 = false :=
  replay_node (cs := [pool6,pool11,pool14]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead6, dead11, dead14])

def pool75 : List FTab := [258048,266305,532671,1069055,2130440,16515072]

set_option maxHeartbeats 0 in
theorem dead75 : fits 5 pool75 = false :=
  replay_node (cs := [pool7,pool16]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead7, dead16])

def pool76 : List FTab := [4095,266305,532671,1065220,2355720,16515072]

set_option maxHeartbeats 0 in
theorem dead76 : fits 5 pool76 = false :=
  replay_node (cs := [pool10,pool16]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead10, dead16])

def pool77 : List FTab := [4095,258048,266305,532671,2130440,16531716]

set_option maxHeartbeats 0 in
theorem dead77 : fits 5 pool77 = false :=
  replay_node (cs := [pool8]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead8])

def pool78 : List FTab := [4095,258048,266305,532671,1065220,16548360]

set_option maxHeartbeats 0 in
theorem dead78 : fits 5 pool78 = false :=
  replay_node (cs := [pool11]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead11])

def pool79 : List FTab := [63,266305,782466,1069055,2130440,16515072]

set_option maxHeartbeats 0 in
theorem dead79 : fits 5 pool79 = false :=
  replay_node (cs := [pool7,pool17]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead7, dead17])

def pool80 : List FTab := [4095,266305,782466,1065220,2130495,16515072]

set_option maxHeartbeats 0 in
theorem dead80 : fits 5 pool80 = false :=
  replay_node (cs := [pool12,pool17,pool18]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead12, dead17, dead18])

def pool81 : List FTab := [4095,266305,782466,1065220,2130440,16515135]

set_option maxHeartbeats 0 in
theorem dead81 : fits 5 pool81 = false :=
  replay_node (cs := [pool13]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead13])

def pool82 : List FTab := [63,4095,266305,782466,2130440,16531716]

set_option maxHeartbeats 0 in
theorem dead82 : fits 5 pool82 = false :=
  replay_node (cs := [pool8,pool18]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead8, dead18])

def pool83 : List FTab := [258048,266305,532610,1069055,2130495,16515072]

set_option maxHeartbeats 0 in
theorem dead83 : fits 5 pool83 = false :=
  replay_node (cs := [pool17,pool9]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead17, dead9])

def pool84 : List FTab := [63,266305,532610,1069055,2355720,16515072]

set_option maxHeartbeats 0 in
theorem dead84 : fits 5 pool84 = false :=
  replay_node (cs := [pool16,pool9]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead16, dead9])

def pool85 : List FTab := [4095,258048,266305,532610,2130495,16531716]

set_option maxHeartbeats 0 in
theorem dead85 : fits 5 pool85 = false :=
  replay_node (cs := [pool18]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead18])

def pool86 : List FTab := [4095,258048,266305,532610,1065220,16548415]

set_option maxHeartbeats 0 in
theorem dead86 : fits 5 pool86 = false :=
  replay_node (cs := [pool14]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead14])

def pool87 : List FTab := [4095,266305,532610,1065220,2355720,16515135]

set_option maxHeartbeats 0 in
theorem dead87 : fits 5 pool87 = false :=
  replay_node (cs := [pool15]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead15])

def pool88 : List FTab := [4032,266367,782527,1065220,2130440,16515072]

set_option maxHeartbeats 0 in
theorem dead88 : fits 5 pool88 = false :=
  replay_node (cs := [pool4,pool19,pool20]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead4, dead19, dead20])

def pool89 : List FTab := [258111,266367,532610,1068996,2130440,16515072]

set_option maxHeartbeats 0 in
theorem dead89 : fits 5 pool89 = false :=
  replay_node (cs := [pool19,pool21]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead19, dead21])

def pool90 : List FTab := [4032,266367,532610,1065220,2355775,16515072]

set_option maxHeartbeats 0 in
theorem dead90 : fits 5 pool90 = false :=
  replay_node (cs := [pool5,pool21]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead5, dead21])

def pool91 : List FTab := [4032,258111,266367,532610,2130440,16531716]

set_option maxHeartbeats 0 in
theorem dead91 : fits 5 pool91 = false :=
  replay_node (cs := [pool20]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead20])

def pool92 : List FTab := [4032,258111,266367,532610,1065220,16548360]

set_option maxHeartbeats 0 in
theorem dead92 : fits 5 pool92 = false :=
  replay_node (cs := [pool6]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead6])

def pool93 : List FTab := [63,270273,782527,1065220,2130440,16515072]

set_option maxHeartbeats 0 in
theorem dead93 : fits 5 pool93 = false :=
  replay_node (cs := [pool4,pool22,pool23]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead4, dead22, dead23])

def pool94 : List FTab := [258111,270273,532610,1065279,2130440,16515072]

set_option maxHeartbeats 0 in
theorem dead94 : fits 5 pool94 = false :=
  replay_node (cs := [pool22,pool24,pool25]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead22, dead24, dead25])

def pool95 : List FTab := [63,270273,532610,1065220,2355775,16515072]

set_option maxHeartbeats 0 in
theorem dead95 : fits 5 pool95 = false :=
  replay_node (cs := [pool5,pool24]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead5, dead24])

def pool96 : List FTab := [258111,270273,532610,1065220,2130440,16515135]

set_option maxHeartbeats 0 in
theorem dead96 : fits 5 pool96 = false :=
  replay_node (cs := [pool23]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead23])

def pool97 : List FTab := [63,258111,270273,532610,1065220,16548360]

set_option maxHeartbeats 0 in
theorem dead97 : fits 5 pool97 = false :=
  replay_node (cs := [pool6,pool25]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead6, dead25])

def pool98 : List FTab := [4032,266305,782527,1065279,2130440,16515072]

set_option maxHeartbeats 0 in
theorem dead98 : fits 5 pool98 = false :=
  replay_node (cs := [pool22,pool7,pool26]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead22, dead7, dead26])

def pool99 : List FTab := [63,266305,782527,1068996,2130440,16515072]

set_option maxHeartbeats 0 in
theorem dead99 : fits 5 pool99 = false :=
  replay_node (cs := [pool19,pool7,pool27]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead19, dead7, dead27])

def pool100 : List FTab := [4032,266305,782527,1065220,2130440,16515135]

set_option maxHeartbeats 0 in
theorem dead100 : fits 5 pool100 = false :=
  replay_node (cs := [pool23,pool27,pool26]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead23, dead27, dead26])

def pool101 : List FTab := [63,4032,266305,782527,2130440,16531716]

set_option maxHeartbeats 0 in
theorem dead101 : fits 5 pool101 = false :=
  replay_node (cs := [pool8,pool20,pool26]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead8, dead20, dead26])

def pool102 : List FTab := [4032,266305,532610,1065279,2355775,16515072]

set_option maxHeartbeats 0 in
theorem dead102 : fits 5 pool102 = false :=
  replay_node (cs := [pool24,pool9]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead24, dead9])

def pool103 : List FTab := [4032,258111,266305,532610,2130440,16531775]

set_option maxHeartbeats 0 in
theorem dead103 : fits 5 pool103 = false :=
  replay_node (cs := [pool26]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead26])

def pool104 : List FTab := [4032,258111,266305,532610,1065279,16548360]

set_option maxHeartbeats 0 in
theorem dead104 : fits 5 pool104 = false :=
  replay_node (cs := [pool25]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead25])

def pool105 : List FTab := [63,266305,532610,1068996,2355775,16515072]

set_option maxHeartbeats 0 in
theorem dead105 : fits 5 pool105 = false :=
  replay_node (cs := [pool21,pool9]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead21, dead9])

def pool106 : List FTab := [258111,266305,532610,1068996,2130440,16515135]

set_option maxHeartbeats 0 in
theorem dead106 : fits 5 pool106 = false :=
  replay_node (cs := [pool27]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead27])

def pool107 : List FTab := [258048,266367,532671,1068996,2130440,16515072]

set_option maxHeartbeats 0 in
theorem dead107 : fits 5 pool107 = false :=
  replay_node (cs := [pool19,pool28]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead19, dead28])

def pool108 : List FTab := [4032,266367,532671,1065220,2355720,16515072]

set_option maxHeartbeats 0 in
theorem dead108 : fits 5 pool108 = false :=
  replay_node (cs := [pool10,pool28]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead10, dead28])

def pool109 : List FTab := [4032,258048,266367,532671,2130440,16531716]

set_option maxHeartbeats 0 in
theorem dead109 : fits 5 pool109 = false :=
  replay_node (cs := [pool20]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead20])

def pool110 : List FTab := [4032,258048,266367,532671,1065220,16548360]

set_option maxHeartbeats 0 in
theorem dead110 : fits 5 pool110 = false :=
  replay_node (cs := [pool11]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead11])

def pool111 : List FTab := [4032,266367,782466,1065279,2130440,16515072]

set_option maxHeartbeats 0 in
theorem dead111 : fits 5 pool111 = false :=
  replay_node (cs := [pool29]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead29])

def pool112 : List FTab := [63,266367,782466,1068996,2130440,16515072]

set_option maxHeartbeats 0 in
theorem dead112 : fits 5 pool112 = false :=
  replay_node (cs := [pool19,pool30,pool31]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead19, dead30, dead31])

def pool113 : List FTab := [4032,266367,782466,1065220,2130495,16515072]

set_option maxHeartbeats 0 in
theorem dead113 : fits 5 pool113 = false :=
  replay_node (cs := [pool12,pool30,pool32]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead12, dead30, dead32])

def pool114 : List FTab := [4032,266367,782466,1065220,2130440,16515135]

set_option maxHeartbeats 0 in
theorem dead114 : fits 5 pool114 = false :=
  replay_node (cs := [pool13,pool31,pool29]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead13, dead31, dead29])

def pool115 : List FTab := [63,4032,266367,782466,2130440,16531716]

set_option maxHeartbeats 0 in
theorem dead115 : fits 5 pool115 = false :=
  replay_node (cs := [pool20,pool32,pool29]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead20, dead32, dead29])

def pool116 : List FTab := [4032,266367,532610,1065279,2355720,16515072]

set_option maxHeartbeats 0 in
theorem dead116 : fits 5 pool116 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool117 : List FTab := [4032,258048,266367,532610,2130440,16531775]

set_option maxHeartbeats 0 in
theorem dead117 : fits 5 pool117 = false :=
  replay_node (cs := [pool29]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead29])

def pool118 : List FTab := [4032,258048,266367,532610,1065279,16548360]

set_option maxHeartbeats 0 in
theorem dead118 : fits 5 pool118 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool119 : List FTab := [258048,266367,532610,1068996,2130495,16515072]

set_option maxHeartbeats 0 in
theorem dead119 : fits 5 pool119 = false :=
  replay_node (cs := [pool30,pool21]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead30, dead21])

def pool120 : List FTab := [63,266367,532610,1068996,2355720,16515072]

set_option maxHeartbeats 0 in
theorem dead120 : fits 5 pool120 = false :=
  replay_node (cs := [pool28,pool21,pool33]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead28, dead21, dead33])

def pool121 : List FTab := [258048,266367,532610,1068996,2130440,16515135]

set_option maxHeartbeats 0 in
theorem dead121 : fits 5 pool121 = false :=
  replay_node (cs := [pool31,pool33]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead31, dead33])

def pool122 : List FTab := [4032,258048,266367,532610,2130495,16531716]

set_option maxHeartbeats 0 in
theorem dead122 : fits 5 pool122 = false :=
  replay_node (cs := [pool32]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead32])

def pool123 : List FTab := [4032,258048,266367,532610,1065220,16548415]

set_option maxHeartbeats 0 in
theorem dead123 : fits 5 pool123 = false :=
  replay_node (cs := [pool14]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead14])

def pool124 : List FTab := [4032,266367,532610,1065220,2355720,16515135]

set_option maxHeartbeats 0 in
theorem dead124 : fits 5 pool124 = false :=
  replay_node (cs := [pool15,pool33]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead15, dead33])

def pool125 : List FTab := [258048,270273,532671,1065279,2130440,16515072]

set_option maxHeartbeats 0 in
theorem dead125 : fits 5 pool125 = false :=
  replay_node (cs := [pool22,pool34,pool35]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead22, dead34, dead35])

def pool126 : List FTab := [258048,270273,532671,1065220,2130495,16515072]

set_option maxHeartbeats 0 in
theorem dead126 : fits 5 pool126 = false :=
  replay_node (cs := [pool36]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead36])

def pool127 : List FTab := [63,270273,532671,1065220,2355720,16515072]

set_option maxHeartbeats 0 in
theorem dead127 : fits 5 pool127 = false :=
  replay_node (cs := [pool10,pool34,pool37]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead10, dead34, dead37])

def pool128 : List FTab := [258048,270273,532671,1065220,2130440,16515135]

set_option maxHeartbeats 0 in
theorem dead128 : fits 5 pool128 = false :=
  replay_node (cs := [pool23,pool37,pool36]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead23, dead37, dead36])

def pool129 : List FTab := [63,258048,270273,532671,1065220,16548360]

set_option maxHeartbeats 0 in
theorem dead129 : fits 5 pool129 = false :=
  replay_node (cs := [pool11,pool35,pool36]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead11, dead35, dead36])

def pool130 : List FTab := [63,270273,782466,1065279,2130440,16515072]

set_option maxHeartbeats 0 in
theorem dead130 : fits 5 pool130 = false :=
  replay_node (cs := [pool22,pool38]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead22, dead38])

def pool131 : List FTab := [63,270273,782466,1335237,2130440,16515072]

set_option maxHeartbeats 0 in
theorem dead131 : fits 5 pool131 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool132 : List FTab := [63,16384,270273,782466,2130440,16515072]

set_option maxHeartbeats 0 in
theorem dead132 : fits 5 pool132 = false :=
  replay_node (cs := [pool39,pool40,pool41]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead39, dead40, dead41])

def pool133 : List FTab := [63,270273,782466,1065220,2130495,16515072]

set_option maxHeartbeats 0 in
theorem dead133 : fits 5 pool133 = false :=
  replay_node (cs := [pool12,pool38]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead12, dead38])

def pool134 : List FTab := [63,512,270273,782466,1065220,16515072]

set_option maxHeartbeats 0 in
theorem dead134 : fits 5 pool134 = false :=
  replay_node (cs := [pool42,pool43,pool44]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead42, dead43, dead44])

def pool135 : List FTab := [63,270273,782466,1065220,2880138,16515072]

set_option maxHeartbeats 0 in
theorem dead135 : fits 5 pool135 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool136 : List FTab := [63,270273,782466,1065220,2130440,16515135]

set_option maxHeartbeats 0 in
theorem dead136 : fits 5 pool136 = false :=
  replay_node (cs := [pool13,pool23]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead13, dead23])

def pool137 : List FTab := [63,270273,782466,2130440,16515072,16531716]

set_option maxHeartbeats 0 in
theorem dead137 : fits 5 pool137 = false :=
  replay_node (cs := [pool45]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead45])

def pool138 : List FTab := [63,270273,782466,1065220,16515072,16548360]

set_option maxHeartbeats 0 in
theorem dead138 : fits 5 pool138 = false :=
  replay_node (cs := [pool45]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead45])

def pool139 : List FTab := [63,270273,782466,1065220,2663050,16515072]

set_option maxHeartbeats 0 in
theorem dead139 : fits 5 pool139 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool140 : List FTab := [63,270273,532610,1065220,2880138,16515072]

set_option maxHeartbeats 0 in
theorem dead140 : fits 5 pool140 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool141 : List FTab := [63,270273,532610,782466,1065220,16548360]

set_option maxHeartbeats 0 in
theorem dead141 : fits 5 pool141 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool142 : List FTab := [63,270273,782466,1065220,2355720,16515072]

set_option maxHeartbeats 0 in
theorem dead142 : fits 5 pool142 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool143 : List FTab := [258048,270273,532610,1065279,2130495,16515072]

set_option maxHeartbeats 0 in
theorem dead143 : fits 5 pool143 = false :=
  replay_node (cs := [pool38,pool24]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead38, dead24])

def pool144 : List FTab := [63,270273,532610,1065279,2355720,16515072]

set_option maxHeartbeats 0 in
theorem dead144 : fits 5 pool144 = false :=
  replay_node (cs := [pool34,pool24]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead34, dead24])

def pool145 : List FTab := [63,258048,270273,532610,1065279,16548360]

set_option maxHeartbeats 0 in
theorem dead145 : fits 5 pool145 = false :=
  replay_node (cs := [pool25,pool35]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead25, dead35])

def pool146 : List FTab := [16447,258048,270273,532610,2130440,16515072]

set_option maxHeartbeats 0 in
theorem dead146 : fits 5 pool146 = false :=
  replay_node (cs := [pool39,pool46,pool47]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead39, dead46, dead47])

def pool147 : List FTab := [63,258048,286657,532610,2130440,16515072]

set_option maxHeartbeats 0 in
theorem dead147 : fits 5 pool147 = false :=
  replay_node (cs := [pool40,pool48,pool49]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead40, dead48, dead49])

def pool148 : List FTab := [63,16384,270273,532610,2355720,16515072]

set_option maxHeartbeats 0 in
theorem dead148 : fits 5 pool148 = false :=
  replay_node (cs := [pool46,pool48]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead46, dead48])

def pool149 : List FTab := [63,258048,270273,532610,2130440,16531456]

set_option maxHeartbeats 0 in
theorem dead149 : fits 5 pool149 = false :=
  replay_node (cs := [pool41]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead41])

def pool150 : List FTab := [63,16384,258048,270273,532610,16548360]

set_option maxHeartbeats 0 in
theorem dead150 : fits 5 pool150 = false :=
  replay_node (cs := [pool47,pool49]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead47, dead49])

def pool151 : List FTab := [63,20480,270273,532610,2130440,16515072]

set_option maxHeartbeats 0 in
theorem dead151 : fits 5 pool151 = false :=
  replay_node (cs := [pool50,pool51]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead50, dead51])

def pool152 : List FTab := [63,270273,532610,1335237,2355720,16515072]

set_option maxHeartbeats 0 in
theorem dead152 : fits 5 pool152 = false :=
  replay_node (cs := [pool52]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead52])

def pool153 : List FTab := [63,258048,270273,532610,1335237,16548360]

set_option maxHeartbeats 0 in
theorem dead153 : fits 5 pool153 = false :=
  replay_node (cs := [pool51]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead51])

def pool154 : List FTab := [63,258048,270273,532610,1065220,16548415]

set_option maxHeartbeats 0 in
theorem dead154 : fits 5 pool154 = false :=
  replay_node (cs := [pool14,pool36]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead14, dead36])

def pool155 : List FTab := [63,270273,532610,1065220,2355720,16515135]

set_option maxHeartbeats 0 in
theorem dead155 : fits 5 pool155 = false :=
  replay_node (cs := [pool15,pool37]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead15, dead37])

def pool156 : List FTab := [63,270273,532610,1065220,2355720,16548360]

set_option maxHeartbeats 0 in
theorem dead156 : fits 5 pool156 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool157 : List FTab := [575,258048,270273,532610,1065220,16515072]

set_option maxHeartbeats 0 in
theorem dead157 : fits 5 pool157 = false :=
  replay_node (cs := [pool42]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead42])

def pool158 : List FTab := [63,258560,270273,532610,1065220,16515072]

set_option maxHeartbeats 0 in
theorem dead158 : fits 5 pool158 = false :=
  replay_node (cs := [pool43]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead43])

def pool159 : List FTab := [63,258048,270273,533122,1065220,16515072]

set_option maxHeartbeats 0 in
theorem dead159 : fits 5 pool159 = false :=
  replay_node (cs := [pool43]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead43])

def pool160 : List FTab := [63,258048,270273,532610,1065220,16515584]

set_option maxHeartbeats 0 in
theorem dead160 : fits 5 pool160 = false :=
  replay_node (cs := [pool44]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead44])

def pool161 : List FTab := [63,258048,270273,532610,16531716,16548360]

set_option maxHeartbeats 0 in
theorem dead161 : fits 5 pool161 = false :=
  replay_node (cs := [pool45]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead45])

def pool162 : List FTab := [63,270273,782466,1331525,2130440,16515072]

set_option maxHeartbeats 0 in
theorem dead162 : fits 5 pool162 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool163 : List FTab := [63,266305,782466,1335237,2130440,16515072]

set_option maxHeartbeats 0 in
theorem dead163 : fits 5 pool163 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool164 : List FTab := [63,266305,270273,782466,2130440,16531716]

set_option maxHeartbeats 0 in
theorem dead164 : fits 5 pool164 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool165 : List FTab := [63,270273,532610,1331525,2355720,16515072]

set_option maxHeartbeats 0 in
theorem dead165 : fits 5 pool165 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool166 : List FTab := [63,258048,270273,532610,1331525,16548360]

set_option maxHeartbeats 0 in
theorem dead166 : fits 5 pool166 = false :=
  replay_node (cs := [pool51]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead51])

def pool167 : List FTab := [63,266305,532610,1335237,2355720,16515072]

set_option maxHeartbeats 0 in
theorem dead167 : fits 5 pool167 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool168 : List FTab := [63,270273,782466,1068996,2130440,16515072]

set_option maxHeartbeats 0 in
theorem dead168 : fits 5 pool168 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool169 : List FTab := [63,270273,532610,1068996,2355720,16515072]

set_option maxHeartbeats 0 in
theorem dead169 : fits 5 pool169 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool170 : List FTab := [63,258048,270273,532610,1068996,16548360]

set_option maxHeartbeats 0 in
theorem dead170 : fits 5 pool170 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool171 : List FTab := [4032,266305,532671,1065279,2355720,16515072]

set_option maxHeartbeats 0 in
theorem dead171 : fits 5 pool171 = false :=
  replay_node (cs := [pool34,pool16]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead34, dead16])

def pool172 : List FTab := [4032,258048,266305,532671,2130440,16531775]

set_option maxHeartbeats 0 in
theorem dead172 : fits 5 pool172 = false :=
  replay_node (cs := [pool26]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead26])

def pool173 : List FTab := [4032,258048,266305,532671,1065279,16548360]

set_option maxHeartbeats 0 in
theorem dead173 : fits 5 pool173 = false :=
  replay_node (cs := [pool35]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead35])

def pool174 : List FTab := [258048,266305,532671,1068996,2130495,16515072]

set_option maxHeartbeats 0 in
theorem dead174 : fits 5 pool174 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool175 : List FTab := [63,266305,532671,1068996,2355720,16515072]

set_option maxHeartbeats 0 in
theorem dead175 : fits 5 pool175 = false :=
  replay_node (cs := [pool28,pool16,pool53]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead28, dead16, dead53])

def pool176 : List FTab := [258048,266305,532671,1068996,2130440,16515135]

set_option maxHeartbeats 0 in
theorem dead176 : fits 5 pool176 = false :=
  replay_node (cs := [pool27,pool53]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead27, dead53])

def pool177 : List FTab := [4032,258048,266305,532671,2130495,16531716]

set_option maxHeartbeats 0 in
theorem dead177 : fits 5 pool177 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool178 : List FTab := [4032,258048,266305,532671,1065220,16548415]

set_option maxHeartbeats 0 in
theorem dead178 : fits 5 pool178 = false :=
  replay_node (cs := [pool36]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead36])

def pool179 : List FTab := [4032,266305,532671,1065220,2355720,16515135]

set_option maxHeartbeats 0 in
theorem dead179 : fits 5 pool179 = false :=
  replay_node (cs := [pool37,pool53]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead37, dead53])

def pool180 : List FTab := [4032,266305,782466,1065279,2130495,16515072]

set_option maxHeartbeats 0 in
theorem dead180 : fits 5 pool180 = false :=
  replay_node (cs := [pool38,pool17]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead38, dead17])

def pool181 : List FTab := [63,4032,266305,782466,2130440,16531775]

set_option maxHeartbeats 0 in
theorem dead181 : fits 5 pool181 = false :=
  replay_node (cs := [pool29,pool26]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead29, dead26])

def pool182 : List FTab := [63,266305,782466,1068996,2130495,16515072]

set_option maxHeartbeats 0 in
theorem dead182 : fits 5 pool182 = false :=
  replay_node (cs := [pool30,pool17]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead30, dead17])

def pool183 : List FTab := [63,266305,782466,1068996,2880138,16515072]

set_option maxHeartbeats 0 in
theorem dead183 : fits 5 pool183 = false :=
  replay_node (cs := [pool54]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead54])

def pool184 : List FTab := [63,512,266305,782466,1068996,16515072]

set_option maxHeartbeats 0 in
theorem dead184 : fits 5 pool184 = false :=
  replay_node (cs := [pool55,pool56]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead55, dead56])

def pool185 : List FTab := [63,266305,782466,1068996,2130440,16515135]

set_option maxHeartbeats 0 in
theorem dead185 : fits 5 pool185 = false :=
  replay_node (cs := [pool31,pool27]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead31, dead27])

def pool186 : List FTab := [63,266305,782466,1068996,2130440,16531716]

set_option maxHeartbeats 0 in
theorem dead186 : fits 5 pool186 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool187 : List FTab := [4032,16447,266305,782466,2130440,16515072]

set_option maxHeartbeats 0 in
theorem dead187 : fits 5 pool187 = false :=
  replay_node (cs := [pool39]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead39])

def pool188 : List FTab := [63,20416,266305,782466,2130440,16515072]

set_option maxHeartbeats 0 in
theorem dead188 : fits 5 pool188 = false :=
  replay_node (cs := [pool40]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead40])

def pool189 : List FTab := [63,4032,282689,782466,2130440,16515072]

set_option maxHeartbeats 0 in
theorem dead189 : fits 5 pool189 = false :=
  replay_node (cs := [pool40]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead40])

def pool190 : List FTab := [63,4032,266305,782466,2130440,16531456]

set_option maxHeartbeats 0 in
theorem dead190 : fits 5 pool190 = false :=
  replay_node (cs := [pool41]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead41])

def pool191 : List FTab := [63,4032,266305,782466,2130495,16531716]

set_option maxHeartbeats 0 in
theorem dead191 : fits 5 pool191 = false :=
  replay_node (cs := [pool18,pool32]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead18, dead32])

def pool192 : List FTab := [575,4032,266305,782466,1065220,16515072]

set_option maxHeartbeats 0 in
theorem dead192 : fits 5 pool192 = false :=
  replay_node (cs := [pool42,pool55,pool57]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead42, dead55, dead57])

def pool193 : List FTab := [63,4032,266305,782978,1065220,16515072]

set_option maxHeartbeats 0 in
theorem dead193 : fits 5 pool193 = false :=
  replay_node (cs := [pool43,pool56,pool58]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead43, dead56, dead58])

def pool194 : List FTab := [63,4032,266305,782466,1065220,16515584]

set_option maxHeartbeats 0 in
theorem dead194 : fits 5 pool194 = false :=
  replay_node (cs := [pool44]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead44])

def pool195 : List FTab := [63,512,4032,266305,782466,16531716]

set_option maxHeartbeats 0 in
theorem dead195 : fits 5 pool195 = false :=
  replay_node (cs := [pool57,pool58]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead57, dead58])

def pool196 : List FTab := [63,640,266305,782466,1065220,16515072]

set_option maxHeartbeats 0 in
theorem dead196 : fits 5 pool196 = false :=
  replay_node (cs := [pool59,pool60]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead59, dead60])

def pool197 : List FTab := [63,4032,266305,782466,2880138,16531716]

set_option maxHeartbeats 0 in
theorem dead197 : fits 5 pool197 = false :=
  replay_node (cs := [pool60]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead60])

def pool198 : List FTab := [63,4032,266305,782466,16531716,16548360]

set_option maxHeartbeats 0 in
theorem dead198 : fits 5 pool198 = false :=
  replay_node (cs := [pool45]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead45])

def pool199 : List FTab := [63,266305,782466,1068996,2663050,16515072]

set_option maxHeartbeats 0 in
theorem dead199 : fits 5 pool199 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool200 : List FTab := [63,266305,532610,1068996,2880138,16515072]

set_option maxHeartbeats 0 in
theorem dead200 : fits 5 pool200 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool201 : List FTab := [63,4032,266305,782466,2663050,16531716]

set_option maxHeartbeats 0 in
theorem dead201 : fits 5 pool201 = false :=
  replay_node (cs := [pool60]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead60])

def pool202 : List FTab := [63,266305,782466,1068996,2355720,16515072]

set_option maxHeartbeats 0 in
theorem dead202 : fits 5 pool202 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool203 : List FTab := [63,4032,266305,782466,2355720,16531716]

set_option maxHeartbeats 0 in
theorem dead203 : fits 5 pool203 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool204 : List FTab := [63,266305,532610,1068996,2355720,16515135]

set_option maxHeartbeats 0 in
theorem dead204 : fits 5 pool204 = false :=
  replay_node (cs := [pool33,pool53]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead33, dead53])

def pool205 : List FTab := [63,266305,532610,1068996,2355720,16548360]

set_option maxHeartbeats 0 in
theorem dead205 : fits 5 pool205 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool206 : List FTab := [575,258048,266305,532610,1068996,16515072]

set_option maxHeartbeats 0 in
theorem dead206 : fits 5 pool206 = false :=
  replay_node (cs := [pool55]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead55])

def pool207 : List FTab := [63,258560,266305,532610,1068996,16515072]

set_option maxHeartbeats 0 in
theorem dead207 : fits 5 pool207 = false :=
  replay_node (cs := [pool56]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead56])

def pool208 : List FTab := [63,258048,266305,533122,1068996,16515072]

set_option maxHeartbeats 0 in
theorem dead208 : fits 5 pool208 = false :=
  replay_node (cs := [pool56]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead56])

def pool209 : List FTab := [63,266305,532610,1068996,2355720,16531716]

set_option maxHeartbeats 0 in
theorem dead209 : fits 5 pool209 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool210 : List FTab := [4032,16447,266305,532610,2355720,16515072]

set_option maxHeartbeats 0 in
theorem dead210 : fits 5 pool210 = false :=
  replay_node (cs := [pool46]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead46])

def pool211 : List FTab := [4032,16447,258048,266305,532610,16548360]

set_option maxHeartbeats 0 in
theorem dead211 : fits 5 pool211 = false :=
  replay_node (cs := [pool47]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead47])

def pool212 : List FTab := [63,20416,266305,532610,2355720,16515072]

set_option maxHeartbeats 0 in
theorem dead212 : fits 5 pool212 = false :=
  replay_node (cs := [pool48]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead48])

def pool213 : List FTab := [63,20416,258048,266305,532610,16548360]

set_option maxHeartbeats 0 in
theorem dead213 : fits 5 pool213 = false :=
  replay_node (cs := [pool49]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead49])

def pool214 : List FTab := [63,4032,282689,532610,2355720,16515072]

set_option maxHeartbeats 0 in
theorem dead214 : fits 5 pool214 = false :=
  replay_node (cs := [pool48]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead48])

def pool215 : List FTab := [63,4032,258048,282689,532610,16548360]

set_option maxHeartbeats 0 in
theorem dead215 : fits 5 pool215 = false :=
  replay_node (cs := [pool49]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead49])

def pool216 : List FTab := [4032,20543,266305,532610,2130440,16515072]

set_option maxHeartbeats 0 in
theorem dead216 : fits 5 pool216 = false :=
  replay_node (cs := [pool50,pool61]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead50, dead61])

def pool217 : List FTab := [63,4032,20480,266305,532610,16548360]

set_option maxHeartbeats 0 in
theorem dead217 : fits 5 pool217 = false :=
  replay_node (cs := [pool61,pool51]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead61, dead51])

def pool218 : List FTab := [575,4032,258048,266305,532610,16531716]

set_option maxHeartbeats 0 in
theorem dead218 : fits 5 pool218 = false :=
  replay_node (cs := [pool57]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead57])

def pool219 : List FTab := [63,4032,258560,266305,532610,16531716]

set_option maxHeartbeats 0 in
theorem dead219 : fits 5 pool219 = false :=
  replay_node (cs := [pool58]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead58])

def pool220 : List FTab := [63,4032,258048,266305,533122,16531716]

set_option maxHeartbeats 0 in
theorem dead220 : fits 5 pool220 = false :=
  replay_node (cs := [pool58]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead58])

def pool221 : List FTab := [703,258048,266305,532610,1065220,16515072]

set_option maxHeartbeats 0 in
theorem dead221 : fits 5 pool221 = false :=
  replay_node (cs := [pool59,pool62]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead59, dead62])

def pool222 : List FTab := [63,640,258048,266305,532610,16531716]

set_option maxHeartbeats 0 in
theorem dead222 : fits 5 pool222 = false :=
  replay_node (cs := [pool62,pool60]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead62, dead60])

def pool223 : List FTab := [63,266305,532610,1068996,2355720,16581648]

set_option maxHeartbeats 0 in
theorem dead223 : fits 5 pool223 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool224 : List FTab := [63,266305,532610,1068996,2355720,16648224]

set_option maxHeartbeats 0 in
theorem dead224 : fits 5 pool224 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool225 : List FTab := [4095,258111,266305,532610,1065220,2130440,16515072]

set_option maxHeartbeats 0 in
theorem dead225 : fits 6 pool225 = false :=
  replay_node (cs := [pool63,pool64,pool65,pool66,pool67,pool68]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead63, dead64, dead65, dead66, dead67, dead68])

def pool226 : List FTab := [63,258048,270335,532610,1065220,2130440,16515072]

set_option maxHeartbeats 0 in
theorem dead226 : fits 6 pool226 = false :=
  replay_node (cs := [pool63,pool69,pool70,pool71,pool72,pool73,pool74]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead63, dead69, dead70, dead71, dead72, dead73, dead74])

def pool227 : List FTab := [4095,258048,266305,532671,1065220,2130440,16515072]

set_option maxHeartbeats 0 in
theorem dead227 : fits 6 pool227 = false :=
  replay_node (cs := [pool69,pool64,pool75,pool76,pool77,pool78]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead69, dead64, dead75, dead76, dead77, dead78])

def pool228 : List FTab := [63,4095,266305,782466,1065220,2130440,16515072]

set_option maxHeartbeats 0 in
theorem dead228 : fits 6 pool228 = false :=
  replay_node (cs := [pool70,pool64,pool79,pool80,pool81,pool82]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead70, dead64, dead79, dead80, dead81, dead82])

def pool229 : List FTab := [63,258048,266305,532610,1069055,2130440,16515072]

set_option maxHeartbeats 0 in
theorem dead229 : fits 6 pool229 = false :=
  replay_node (cs := [pool65,pool75,pool79,pool83,pool84]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead65, dead75, dead79, dead83, dead84])

def pool230 : List FTab := [4095,258048,266305,532610,1065220,2130495,16515072]

set_option maxHeartbeats 0 in
theorem dead230 : fits 6 pool230 = false :=
  replay_node (cs := [pool71,pool80,pool83,pool66,pool85,pool86]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead71, dead80, dead83, dead66, dead85, dead86])

def pool231 : List FTab := [63,4095,266305,532610,1065220,2355720,16515072]

set_option maxHeartbeats 0 in
theorem dead231 : fits 6 pool231 = false :=
  replay_node (cs := [pool72,pool76,pool84,pool66,pool87]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead72, dead76, dead84, dead66, dead87])

def pool232 : List FTab := [4095,258048,266305,532610,1065220,2130440,16515135]

set_option maxHeartbeats 0 in
theorem dead232 : fits 6 pool232 = false :=
  replay_node (cs := [pool73,pool81,pool87,pool86]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead73, dead81, dead87, dead86])

def pool233 : List FTab := [63,4095,258048,266305,532610,2130440,16531716]

set_option maxHeartbeats 0 in
theorem dead233 : fits 6 pool233 = false :=
  replay_node (cs := [pool67,pool77,pool82,pool85]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead67, dead77, dead82, dead85])

def pool234 : List FTab := [63,4095,258048,266305,532610,1065220,16548360]

set_option maxHeartbeats 0 in
theorem dead234 : fits 6 pool234 = false :=
  replay_node (cs := [pool68,pool74,pool78,pool86]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead68, dead74, dead78, dead86])

def pool235 : List FTab := [4032,258111,266367,532610,1065220,2130440,16515072]

set_option maxHeartbeats 0 in
theorem dead235 : fits 6 pool235 = false :=
  replay_node (cs := [pool63,pool88,pool89,pool90,pool91,pool92]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead63, dead88, dead89, dead90, dead91, dead92])

def pool236 : List FTab := [63,258111,270273,532610,1065220,2130440,16515072]

set_option maxHeartbeats 0 in
theorem dead236 : fits 6 pool236 = false :=
  replay_node (cs := [pool63,pool93,pool94,pool95,pool96,pool97]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead63, dead93, dead94, dead95, dead96, dead97])

def pool237 : List FTab := [63,4032,266305,782527,1065220,2130440,16515072]

set_option maxHeartbeats 0 in
theorem dead237 : fits 6 pool237 = false :=
  replay_node (cs := [pool64,pool88,pool93,pool98,pool99,pool100,pool101]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead64, dead88, dead93, dead98, dead99, dead100, dead101])

def pool238 : List FTab := [4032,258111,266305,532610,1065279,2130440,16515072]

set_option maxHeartbeats 0 in
theorem dead238 : fits 6 pool238 = false :=
  replay_node (cs := [pool94,pool98,pool65,pool102,pool103,pool104]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead94, dead98, dead65, dead102, dead103, dead104])

def pool239 : List FTab := [63,258111,266305,532610,1068996,2130440,16515072]

set_option maxHeartbeats 0 in
theorem dead239 : fits 6 pool239 = false :=
  replay_node (cs := [pool89,pool99,pool65,pool105,pool106]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead89, dead99, dead65, dead105, dead106])

def pool240 : List FTab := [63,4032,266305,532610,1065220,2355775,16515072]

set_option maxHeartbeats 0 in
theorem dead240 : fits 6 pool240 = false :=
  replay_node (cs := [pool66,pool90,pool95,pool102,pool105]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead66, dead90, dead95, dead102, dead105])

def pool241 : List FTab := [4032,258111,266305,532610,1065220,2130440,16515135]

set_option maxHeartbeats 0 in
theorem dead241 : fits 6 pool241 = false :=
  replay_node (cs := [pool96,pool100,pool106,pool103]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead96, dead100, dead106, dead103])

def pool242 : List FTab := [63,4032,258111,266305,532610,2130440,16531716]

set_option maxHeartbeats 0 in
theorem dead242 : fits 6 pool242 = false :=
  replay_node (cs := [pool67,pool91,pool101,pool103]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead67, dead91, dead101, dead103])

def pool243 : List FTab := [63,4032,258111,266305,532610,1065220,16548360]

set_option maxHeartbeats 0 in
theorem dead243 : fits 6 pool243 = false :=
  replay_node (cs := [pool68,pool92,pool97,pool104]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead68, dead92, dead97, dead104])

def pool244 : List FTab := [4032,258048,266367,532671,1065220,2130440,16515072]

set_option maxHeartbeats 0 in
theorem dead244 : fits 6 pool244 = false :=
  replay_node (cs := [pool69,pool88,pool107,pool108,pool109,pool110]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead69, dead88, dead107, dead108, dead109, dead110])

def pool245 : List FTab := [63,4032,266367,782466,1065220,2130440,16515072]

set_option maxHeartbeats 0 in
theorem dead245 : fits 6 pool245 = false :=
  replay_node (cs := [pool70,pool88,pool111,pool112,pool113,pool114,pool115]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead70, dead88, dead111, dead112, dead113, dead114, dead115])

def pool246 : List FTab := [4032,258048,266367,532610,1065279,2130440,16515072]

set_option maxHeartbeats 0 in
theorem dead246 : fits 6 pool246 = false :=
  replay_node (cs := [pool111,pool116,pool117,pool118]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead111, dead116, dead117, dead118])

def pool247 : List FTab := [63,258048,266367,532610,1068996,2130440,16515072]

set_option maxHeartbeats 0 in
theorem dead247 : fits 6 pool247 = false :=
  replay_node (cs := [pool89,pool107,pool112,pool119,pool120,pool121]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead89, dead107, dead112, dead119, dead120, dead121])

def pool248 : List FTab := [4032,258048,266367,532610,1065220,2130495,16515072]

set_option maxHeartbeats 0 in
theorem dead248 : fits 6 pool248 = false :=
  replay_node (cs := [pool71,pool113,pool119,pool90,pool122,pool123]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead71, dead113, dead119, dead90, dead122, dead123])

def pool249 : List FTab := [63,4032,266367,532610,1065220,2355720,16515072]

set_option maxHeartbeats 0 in
theorem dead249 : fits 6 pool249 = false :=
  replay_node (cs := [pool72,pool108,pool116,pool120,pool90,pool124]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead72, dead108, dead116, dead120, dead90, dead124])

def pool250 : List FTab := [4032,258048,266367,532610,1065220,2130440,16515135]

set_option maxHeartbeats 0 in
theorem dead250 : fits 6 pool250 = false :=
  replay_node (cs := [pool73,pool114,pool121,pool124,pool117,pool123]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead73, dead114, dead121, dead124, dead117, dead123])

def pool251 : List FTab := [63,4032,258048,266367,532610,2130440,16531716]

set_option maxHeartbeats 0 in
theorem dead251 : fits 6 pool251 = false :=
  replay_node (cs := [pool91,pool109,pool115,pool122,pool117]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead91, dead109, dead115, dead122, dead117])

def pool252 : List FTab := [63,4032,258048,266367,532610,1065220,16548360]

set_option maxHeartbeats 0 in
theorem dead252 : fits 6 pool252 = false :=
  replay_node (cs := [pool92,pool74,pool110,pool118,pool123]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead92, dead74, dead110, dead118, dead123])

def pool253 : List FTab := [63,258048,270273,532671,1065220,2130440,16515072]

set_option maxHeartbeats 0 in
theorem dead253 : fits 6 pool253 = false :=
  replay_node (cs := [pool69,pool93,pool125,pool126,pool127,pool128,pool129]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead69, dead93, dead125, dead126, dead127, dead128, dead129])

def pool254 : List FTab := [63,270273,782466,1065220,2130440,16515072]

set_option maxHeartbeats 0 in
theorem dead254 : fits 6 pool254 = false :=
  replay_node (cs := [pool70,pool93,pool130,pool131,pool132,pool133,pool134,pool135,pool136,pool137,pool138]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead70, dead93, dead130, dead131, dead132, dead133, dead134, dead135, dead136, dead137, dead138])

def pool255 : List FTab := [63,270273,532610,782466,1065220,2130440,16515072]

set_option maxHeartbeats 0 in
theorem dead255 : fits 6 pool255 = false :=
  replay_node (cs := [pool139,pool140,pool141]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead139, dead140, dead141])

def pool256 : List FTab := [63,258048,270273,782466,1065220,2130440,16515072]

set_option maxHeartbeats 0 in
theorem dead256 : fits 6 pool256 = false :=
  replay_node (cs := [pool132,pool142]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead132, dead142])

def pool257 : List FTab := [63,258048,270273,532610,1065279,2130440,16515072]

set_option maxHeartbeats 0 in
theorem dead257 : fits 6 pool257 = false :=
  replay_node (cs := [pool94,pool125,pool130,pool143,pool144,pool145]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead94, dead125, dead130, dead143, dead144, dead145])

def pool258 : List FTab := [63,16384,258048,270273,532610,2130440,16515072]

set_option maxHeartbeats 0 in
theorem dead258 : fits 6 pool258 = false :=
  replay_node (cs := [pool146,pool147,pool132,pool148,pool149,pool150]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead146, dead147, dead132, dead148, dead149, dead150])

def pool259 : List FTab := [63,258048,270273,532610,1335237,2130440,16515072]

set_option maxHeartbeats 0 in
theorem dead259 : fits 6 pool259 = false :=
  replay_node (cs := [pool131,pool151,pool152,pool153]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead131, dead151, dead152, dead153])

def pool260 : List FTab := [63,258048,270273,532610,1065220,2130495,16515072]

set_option maxHeartbeats 0 in
theorem dead260 : fits 6 pool260 = false :=
  replay_node (cs := [pool71,pool126,pool133,pool143,pool95,pool154]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead71, dead126, dead133, dead143, dead95, dead154])

def pool261 : List FTab := [63,270273,532610,1065220,2355720,16515072]

set_option maxHeartbeats 0 in
theorem dead261 : fits 6 pool261 = false :=
  replay_node (cs := [pool72,pool127,pool144,pool152,pool95,pool140,pool148,pool155]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead72, dead127, dead144, dead152, dead95, dead140, dead148, dead155])

def pool262 : List FTab := [63,270273,532610,1065220,2130440,2355720,16515072]

set_option maxHeartbeats 0 in
theorem dead262 : fits 6 pool262 = false :=
  replay_node (cs := [pool156]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead156])

def pool263 : List FTab := [63,258048,270273,532610,1065220,2355720,16515072]

set_option maxHeartbeats 0 in
theorem dead263 : fits 6 pool263 = false :=
  replay_node (cs := [pool142,pool148]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead142, dead148])

def pool264 : List FTab := [63,512,258048,270273,532610,1065220,16515072]

set_option maxHeartbeats 0 in
theorem dead264 : fits 6 pool264 = false :=
  replay_node (cs := [pool157,pool158,pool159,pool134,pool160]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead157, dead158, dead159, dead134, dead160])

def pool265 : List FTab := [63,258048,270273,532610,1065220,2663050,16515072]

set_option maxHeartbeats 0 in
theorem dead265 : fits 6 pool265 = false :=
  replay_node (cs := [pool139,pool140]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead139, dead140])

def pool266 : List FTab := [63,258048,270273,532610,1065220,2130440,16515135]

set_option maxHeartbeats 0 in
theorem dead266 : fits 6 pool266 = false :=
  replay_node (cs := [pool96,pool73,pool128,pool136,pool155,pool154]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead96, dead73, dead128, dead136, dead155, dead154])

def pool267 : List FTab := [63,258048,270273,532610,2130440,16515072,16531716]

set_option maxHeartbeats 0 in
theorem dead267 : fits 6 pool267 = false :=
  replay_node (cs := [pool137,pool161]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead137, dead161])

def pool268 : List FTab := [63,258048,270273,532610,1065220,16548360]

set_option maxHeartbeats 0 in
theorem dead268 : fits 6 pool268 = false :=
  replay_node (cs := [pool97,pool74,pool129,pool141,pool145,pool150,pool153,pool154]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead97, dead74, dead129, dead141, dead145, dead150, dead153, dead154])

def pool269 : List FTab := [63,258048,270273,532610,1065220,16515072,16548360]

set_option maxHeartbeats 0 in
theorem dead269 : fits 6 pool269 = false :=
  replay_node (cs := [pool138,pool161]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead138, dead161])

def pool270 : List FTab := [63,258048,270273,532610,1065220,2130440,16548360]

set_option maxHeartbeats 0 in
theorem dead270 : fits 6 pool270 = false :=
  replay_node (cs := [pool156]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead156])

def pool271 : List FTab := [63,266305,270273,782466,1065220,2130440,16515072]

set_option maxHeartbeats 0 in
theorem dead271 : fits 6 pool271 = false :=
  replay_node (cs := [pool162,pool163,pool164]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead162, dead163, dead164])

def pool272 : List FTab := [63,258048,270273,532610,1331525,2130440,16515072]

set_option maxHeartbeats 0 in
theorem dead272 : fits 6 pool272 = false :=
  replay_node (cs := [pool162,pool151,pool165,pool166]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead162, dead151, dead165, dead166])

def pool273 : List FTab := [63,258048,266305,532610,1335237,2130440,16515072]

set_option maxHeartbeats 0 in
theorem dead273 : fits 6 pool273 = false :=
  replay_node (cs := [pool163,pool167]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead163, dead167])

def pool274 : List FTab := [63,266305,270273,532610,1065220,2355720,16515072]

set_option maxHeartbeats 0 in
theorem dead274 : fits 6 pool274 = false :=
  replay_node (cs := [pool165,pool167]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead165, dead167])

def pool275 : List FTab := [63,258048,266305,270273,532610,2130440,16531716]

set_option maxHeartbeats 0 in
theorem dead275 : fits 6 pool275 = false :=
  replay_node (cs := [pool164]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead164])

def pool276 : List FTab := [63,258048,266305,270273,532610,1065220,16548360]

set_option maxHeartbeats 0 in
theorem dead276 : fits 6 pool276 = false :=
  replay_node (cs := [pool166]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead166])

def pool277 : List FTab := [63,4032,270273,782466,1065220,2130440,16515072]

set_option maxHeartbeats 0 in
theorem dead277 : fits 6 pool277 = false :=
  replay_node (cs := [pool168,pool134]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead168, dead134])

def pool278 : List FTab := [63,258048,270273,532610,1068996,2130440,16515072]

set_option maxHeartbeats 0 in
theorem dead278 : fits 6 pool278 = false :=
  replay_node (cs := [pool168,pool169,pool170]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead168, dead169, dead170])

def pool279 : List FTab := [63,4032,270273,532610,1065220,2355720,16515072]

set_option maxHeartbeats 0 in
theorem dead279 : fits 6 pool279 = false :=
  replay_node (cs := [pool169]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead169])

def pool280 : List FTab := [63,4032,258048,270273,532610,1065220,16548360]

set_option maxHeartbeats 0 in
theorem dead280 : fits 6 pool280 = false :=
  replay_node (cs := [pool170]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead170])

def pool281 : List FTab := [4032,258048,266305,532671,1065279,2130440,16515072]

set_option maxHeartbeats 0 in
theorem dead281 : fits 6 pool281 = false :=
  replay_node (cs := [pool125,pool98,pool75,pool171,pool172,pool173]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead125, dead98, dead75, dead171, dead172, dead173])

def pool282 : List FTab := [63,258048,266305,532671,1068996,2130440,16515072]

set_option maxHeartbeats 0 in
theorem dead282 : fits 6 pool282 = false :=
  replay_node (cs := [pool107,pool99,pool75,pool174,pool175,pool176]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead107, dead99, dead75, dead174, dead175, dead176])

def pool283 : List FTab := [4032,258048,266305,532671,1065220,2130495,16515072]

set_option maxHeartbeats 0 in
theorem dead283 : fits 6 pool283 = false :=
  replay_node (cs := [pool126,pool174,pool177,pool178]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead126, dead174, dead177, dead178])

def pool284 : List FTab := [63,4032,266305,532671,1065220,2355720,16515072]

set_option maxHeartbeats 0 in
theorem dead284 : fits 6 pool284 = false :=
  replay_node (cs := [pool76,pool108,pool127,pool171,pool175,pool179]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead76, dead108, dead127, dead171, dead175, dead179])

def pool285 : List FTab := [4032,258048,266305,532671,1065220,2130440,16515135]

set_option maxHeartbeats 0 in
theorem dead285 : fits 6 pool285 = false :=
  replay_node (cs := [pool128,pool100,pool176,pool179,pool172,pool178]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead128, dead100, dead176, dead179, dead172, dead178])

def pool286 : List FTab := [63,4032,258048,266305,532671,2130440,16531716]

set_option maxHeartbeats 0 in
theorem dead286 : fits 6 pool286 = false :=
  replay_node (cs := [pool77,pool109,pool101,pool177,pool172]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead77, dead109, dead101, dead177, dead172])

def pool287 : List FTab := [63,4032,258048,266305,532671,1065220,16548360]

set_option maxHeartbeats 0 in
theorem dead287 : fits 6 pool287 = false :=
  replay_node (cs := [pool78,pool110,pool129,pool173,pool178]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead78, dead110, dead129, dead173, dead178])

def pool288 : List FTab := [63,4032,266305,782466,1065279,2130440,16515072]

set_option maxHeartbeats 0 in
theorem dead288 : fits 6 pool288 = false :=
  replay_node (cs := [pool111,pool130,pool98,pool79,pool180,pool181]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead111, dead130, dead98, dead79, dead180, dead181])

def pool289 : List FTab := [63,266305,782466,1068996,2130440,16515072]

set_option maxHeartbeats 0 in
theorem dead289 : fits 6 pool289 = false :=
  replay_node (cs := [pool112,pool99,pool79,pool163,pool182,pool183,pool184,pool185]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead112, dead99, dead79, dead163, dead182, dead183, dead184, dead185])

def pool290 : List FTab := [63,266305,782466,1065220,1068996,2130440,16515072]

set_option maxHeartbeats 0 in
theorem dead290 : fits 6 pool290 = false :=
  replay_node (cs := [pool186]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead186])

def pool291 : List FTab := [63,4032,266305,782466,1068996,2130440,16515072]

set_option maxHeartbeats 0 in
theorem dead291 : fits 6 pool291 = false :=
  replay_node (cs := [pool168,pool184]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead168, dead184])

def pool292 : List FTab := [63,4032,266305,782466,1331525,2130440,16515072]

set_option maxHeartbeats 0 in
theorem dead292 : fits 6 pool292 = false :=
  replay_node (cs := [pool162,pool163]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead162, dead163])

def pool293 : List FTab := [63,4032,16384,266305,782466,2130440,16515072]

set_option maxHeartbeats 0 in
theorem dead293 : fits 6 pool293 = false :=
  replay_node (cs := [pool187,pool188,pool132,pool189,pool190]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead187, dead188, dead132, dead189, dead190])

def pool294 : List FTab := [63,4032,266305,782466,1065220,2130495,16515072]

set_option maxHeartbeats 0 in
theorem dead294 : fits 6 pool294 = false :=
  replay_node (cs := [pool80,pool113,pool133,pool180,pool182,pool191]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead80, dead113, dead133, dead180, dead182, dead191])

def pool295 : List FTab := [63,512,4032,266305,782466,1065220,16515072]

set_option maxHeartbeats 0 in
theorem dead295 : fits 6 pool295 = false :=
  replay_node (cs := [pool192,pool134,pool193,pool184,pool194,pool195]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead192, dead134, dead193, dead184, dead194, dead195])

def pool296 : List FTab := [63,4032,266305,782466,1065220,2880138,16515072]

set_option maxHeartbeats 0 in
theorem dead296 : fits 6 pool296 = false :=
  replay_node (cs := [pool135,pool183,pool196,pool197]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead135, dead183, dead196, dead197])

def pool297 : List FTab := [63,4032,266305,782466,1065220,2130440,16515135]

set_option maxHeartbeats 0 in
theorem dead297 : fits 6 pool297 = false :=
  replay_node (cs := [pool81,pool114,pool136,pool100,pool185,pool181]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead81, dead114, dead136, dead100, dead185, dead181])

def pool298 : List FTab := [63,4032,266305,782466,2130440,16531716]

set_option maxHeartbeats 0 in
theorem dead298 : fits 6 pool298 = false :=
  replay_node (cs := [pool82,pool115,pool164,pool101,pool191,pool195,pool197,pool181]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead82, dead115, dead164, dead101, dead191, dead195, dead197, dead181])

def pool299 : List FTab := [63,4032,266305,782466,2130440,16515072,16531716]

set_option maxHeartbeats 0 in
theorem dead299 : fits 6 pool299 = false :=
  replay_node (cs := [pool137,pool198]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead137, dead198])

def pool300 : List FTab := [63,4032,266305,782466,1065220,2130440,16531716]

set_option maxHeartbeats 0 in
theorem dead300 : fits 6 pool300 = false :=
  replay_node (cs := [pool186]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead186])

def pool301 : List FTab := [63,4032,266305,782466,1065220,16515072,16548360]

set_option maxHeartbeats 0 in
theorem dead301 : fits 6 pool301 = false :=
  replay_node (cs := [pool138,pool198]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead138, dead198])

def pool302 : List FTab := [63,266305,532610,782466,1068996,2130440,16515072]

set_option maxHeartbeats 0 in
theorem dead302 : fits 6 pool302 = false :=
  replay_node (cs := [pool199,pool200]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead199, dead200])

def pool303 : List FTab := [63,4032,266305,782466,1065220,2663050,16515072]

set_option maxHeartbeats 0 in
theorem dead303 : fits 6 pool303 = false :=
  replay_node (cs := [pool139,pool199,pool196,pool201]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead139, dead199, dead196, dead201])

def pool304 : List FTab := [63,4032,266305,532610,1065220,2880138,16515072]

set_option maxHeartbeats 0 in
theorem dead304 : fits 6 pool304 = false :=
  replay_node (cs := [pool140,pool200]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead140, dead200])

def pool305 : List FTab := [63,4032,266305,532610,782466,2130440,16531716]

set_option maxHeartbeats 0 in
theorem dead305 : fits 6 pool305 = false :=
  replay_node (cs := [pool201]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead201])

def pool306 : List FTab := [63,4032,266305,532610,782466,1065220,16548360]

set_option maxHeartbeats 0 in
theorem dead306 : fits 6 pool306 = false :=
  replay_node (cs := [pool141]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead141])

def pool307 : List FTab := [63,258048,266305,782466,1068996,2130440,16515072]

set_option maxHeartbeats 0 in
theorem dead307 : fits 6 pool307 = false :=
  replay_node (cs := [pool202]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead202])

def pool308 : List FTab := [63,4032,266305,782466,1065220,2355720,16515072]

set_option maxHeartbeats 0 in
theorem dead308 : fits 6 pool308 = false :=
  replay_node (cs := [pool142,pool202,pool203]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead142, dead202, dead203])

def pool309 : List FTab := [63,4032,258048,266305,782466,2130440,16531716]

set_option maxHeartbeats 0 in
theorem dead309 : fits 6 pool309 = false :=
  replay_node (cs := [pool203]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead203])

def pool310 : List FTab := [4032,258048,266305,532610,1065279,2130495,16515072]

set_option maxHeartbeats 0 in
theorem dead310 : fits 6 pool310 = false :=
  replay_node (cs := [pool143,pool180,pool83,pool102]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead143, dead180, dead83, dead102])

def pool311 : List FTab := [63,4032,266305,532610,1065279,2355720,16515072]

set_option maxHeartbeats 0 in
theorem dead311 : fits 6 pool311 = false :=
  replay_node (cs := [pool116,pool144,pool171,pool84,pool102]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead116, dead144, dead171, dead84, dead102])

def pool312 : List FTab := [63,4032,258048,266305,532610,2130440,16531775]

set_option maxHeartbeats 0 in
theorem dead312 : fits 6 pool312 = false :=
  replay_node (cs := [pool103,pool117,pool172,pool181]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead103, dead117, dead172, dead181])

def pool313 : List FTab := [63,4032,258048,266305,532610,1065279,16548360]

set_option maxHeartbeats 0 in
theorem dead313 : fits 6 pool313 = false :=
  replay_node (cs := [pool104,pool118,pool145,pool173]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead104, dead118, dead145, dead173])

def pool314 : List FTab := [63,258048,266305,532610,1068996,2130495,16515072]

set_option maxHeartbeats 0 in
theorem dead314 : fits 6 pool314 = false :=
  replay_node (cs := [pool119,pool174,pool182,pool83,pool105]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead119, dead174, dead182, dead83, dead105])

def pool315 : List FTab := [63,266305,532610,1068996,2355720,16515072]

set_option maxHeartbeats 0 in
theorem dead315 : fits 6 pool315 = false :=
  replay_node (cs := [pool120,pool175,pool84,pool167,pool105,pool200,pool204]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead120, dead175, dead84, dead167, dead105, dead200, dead204])

def pool316 : List FTab := [63,266305,532610,1068996,2130440,2355720,16515072]

set_option maxHeartbeats 0 in
theorem dead316 : fits 6 pool316 = false :=
  replay_node (cs := [pool205]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead205])

def pool317 : List FTab := [63,258048,266305,532610,1068996,2355720,16515072]

set_option maxHeartbeats 0 in
theorem dead317 : fits 6 pool317 = false :=
  replay_node (cs := [pool202]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead202])

def pool318 : List FTab := [63,258048,266305,532610,1068996,2663050,16515072]

set_option maxHeartbeats 0 in
theorem dead318 : fits 6 pool318 = false :=
  replay_node (cs := [pool199,pool200]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead199, dead200])

def pool319 : List FTab := [63,512,258048,266305,532610,1068996,16515072]

set_option maxHeartbeats 0 in
theorem dead319 : fits 6 pool319 = false :=
  replay_node (cs := [pool206,pool207,pool208,pool184]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead206, dead207, dead208, dead184])

def pool320 : List FTab := [63,258048,266305,532610,1068996,2130440,16515135]

set_option maxHeartbeats 0 in
theorem dead320 : fits 6 pool320 = false :=
  replay_node (cs := [pool106,pool121,pool176,pool185,pool204]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead106, dead121, dead176, dead185, dead204])

def pool321 : List FTab := [63,258048,266305,532610,1068996,2130440,16548360]

set_option maxHeartbeats 0 in
theorem dead321 : fits 6 pool321 = false :=
  replay_node (cs := [pool205]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead205])

def pool322 : List FTab := [63,266305,532610,1065220,1068996,2355720,16515072]

set_option maxHeartbeats 0 in
theorem dead322 : fits 6 pool322 = false :=
  replay_node (cs := [pool209]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead209])

def pool323 : List FTab := [63,258048,266305,532610,1068996,2130440,16531716]

set_option maxHeartbeats 0 in
theorem dead323 : fits 6 pool323 = false :=
  replay_node (cs := [pool186,pool209]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead186, dead209])

def pool324 : List FTab := [63,4032,266305,532610,1068996,2355720,16515072]

set_option maxHeartbeats 0 in
theorem dead324 : fits 6 pool324 = false :=
  replay_node (cs := [pool169]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead169])

def pool325 : List FTab := [63,4032,258048,266305,532610,1068996,16548360]

set_option maxHeartbeats 0 in
theorem dead325 : fits 6 pool325 = false :=
  replay_node (cs := [pool170]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead170])

def pool326 : List FTab := [4032,16447,258048,266305,532610,2130440,16515072]

set_option maxHeartbeats 0 in
theorem dead326 : fits 6 pool326 = false :=
  replay_node (cs := [pool146,pool187,pool210,pool211]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead146, dead187, dead210, dead211])

def pool327 : List FTab := [63,20416,258048,266305,532610,2130440,16515072]

set_option maxHeartbeats 0 in
theorem dead327 : fits 6 pool327 = false :=
  replay_node (cs := [pool147,pool188,pool212,pool213]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead147, dead188, dead212, dead213])

def pool328 : List FTab := [63,4032,258048,282689,532610,2130440,16515072]

set_option maxHeartbeats 0 in
theorem dead328 : fits 6 pool328 = false :=
  replay_node (cs := [pool147,pool189,pool214,pool215]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead147, dead189, dead214, dead215])

def pool329 : List FTab := [63,4032,16384,266305,532610,2355720,16515072]

set_option maxHeartbeats 0 in
theorem dead329 : fits 6 pool329 = false :=
  replay_node (cs := [pool210,pool212,pool148,pool214]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead210, dead212, dead148, dead214])

def pool330 : List FTab := [63,4032,258048,266305,532610,2130440,16531456]

set_option maxHeartbeats 0 in
theorem dead330 : fits 6 pool330 = false :=
  replay_node (cs := [pool149,pool190]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead149, dead190])

def pool331 : List FTab := [63,4032,16384,258048,266305,532610,16548360]

set_option maxHeartbeats 0 in
theorem dead331 : fits 6 pool331 = false :=
  replay_node (cs := [pool211,pool213,pool150,pool215]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead211, dead213, dead150, dead215])

def pool332 : List FTab := [63,4032,20480,266305,532610,2130440,16515072]

set_option maxHeartbeats 0 in
theorem dead332 : fits 6 pool332 = false :=
  replay_node (cs := [pool216,pool151,pool217]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead216, dead151, dead217])

def pool333 : List FTab := [63,4032,266305,532610,1331525,2355720,16515072]

set_option maxHeartbeats 0 in
theorem dead333 : fits 6 pool333 = false :=
  replay_node (cs := [pool165,pool167]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead165, dead167])

def pool334 : List FTab := [63,4032,258048,266305,532610,1331525,16548360]

set_option maxHeartbeats 0 in
theorem dead334 : fits 6 pool334 = false :=
  replay_node (cs := [pool166,pool217]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead166, dead217])

def pool335 : List FTab := [63,4032,258048,266305,532610,2130495,16531716]

set_option maxHeartbeats 0 in
theorem dead335 : fits 6 pool335 = false :=
  replay_node (cs := [pool85,pool122,pool177,pool191]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead85, dead122, dead177, dead191])

def pool336 : List FTab := [63,4032,258048,266305,532610,1065220,16548415]

set_option maxHeartbeats 0 in
theorem dead336 : fits 6 pool336 = false :=
  replay_node (cs := [pool86,pool123,pool154,pool178]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead86, dead123, dead154, dead178])

def pool337 : List FTab := [575,4032,258048,266305,532610,1065220,16515072]

set_option maxHeartbeats 0 in
theorem dead337 : fits 6 pool337 = false :=
  replay_node (cs := [pool157,pool192,pool206,pool218]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead157, dead192, dead206, dead218])

def pool338 : List FTab := [63,4032,258560,266305,532610,1065220,16515072]

set_option maxHeartbeats 0 in
theorem dead338 : fits 6 pool338 = false :=
  replay_node (cs := [pool158,pool193,pool207,pool219]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead158, dead193, dead207, dead219])

def pool339 : List FTab := [63,4032,258048,266305,533122,1065220,16515072]

set_option maxHeartbeats 0 in
theorem dead339 : fits 6 pool339 = false :=
  replay_node (cs := [pool159,pool193,pool208,pool220]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead159, dead193, dead208, dead220])

def pool340 : List FTab := [63,4032,258048,266305,532610,1065220,16515584]

set_option maxHeartbeats 0 in
theorem dead340 : fits 6 pool340 = false :=
  replay_node (cs := [pool160,pool194]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead160, dead194])

def pool341 : List FTab := [63,512,4032,258048,266305,532610,16531716]

set_option maxHeartbeats 0 in
theorem dead341 : fits 6 pool341 = false :=
  replay_node (cs := [pool218,pool219,pool220,pool195]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead218, dead219, dead220, dead195])

def pool342 : List FTab := [63,4032,266305,532610,1065220,2355720,16515135]

set_option maxHeartbeats 0 in
theorem dead342 : fits 6 pool342 = false :=
  replay_node (cs := [pool87,pool124,pool155,pool179,pool204]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead87, dead124, dead155, dead179, dead204])

def pool343 : List FTab := [63,4032,266305,532610,1065220,2355720,16531716]

set_option maxHeartbeats 0 in
theorem dead343 : fits 6 pool343 = false :=
  replay_node (cs := [pool209]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead209])

def pool344 : List FTab := [63,4032,266305,532610,1065220,2355720,16548360]

set_option maxHeartbeats 0 in
theorem dead344 : fits 6 pool344 = false :=
  replay_node (cs := [pool156,pool205]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead156, dead205])

def pool345 : List FTab := [63,4032,258048,266305,532610,2355720,16531716]

set_option maxHeartbeats 0 in
theorem dead345 : fits 6 pool345 = false :=
  replay_node (cs := [pool203]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead203])

def pool346 : List FTab := [63,640,258048,266305,532610,1065220,16515072]

set_option maxHeartbeats 0 in
theorem dead346 : fits 6 pool346 = false :=
  replay_node (cs := [pool221,pool196,pool222]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead221, dead196, dead222])

def pool347 : List FTab := [63,4032,258048,266305,532610,2663050,16531716]

set_option maxHeartbeats 0 in
theorem dead347 : fits 6 pool347 = false :=
  replay_node (cs := [pool201,pool222]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead201, dead222])

def pool348 : List FTab := [63,4032,258048,266305,532610,16531716,16548360]

set_option maxHeartbeats 0 in
theorem dead348 : fits 6 pool348 = false :=
  replay_node (cs := [pool161,pool198]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead161, dead198])

def pool349 : List FTab := [0,63,270273,782466,1065220,2130440,16515072]

set_option maxHeartbeats 0 in
theorem dead349 : fits 6 pool349 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool350 : List FTab := [0,63,270273,532610,1065220,2355720,16515072]

set_option maxHeartbeats 0 in
theorem dead350 : fits 6 pool350 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool351 : List FTab := [0,63,258048,270273,532610,1065220,16548360]

set_option maxHeartbeats 0 in
theorem dead351 : fits 6 pool351 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool352 : List FTab := [0,63,266305,782466,1068996,2130440,16515072]

set_option maxHeartbeats 0 in
theorem dead352 : fits 6 pool352 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool353 : List FTab := [0,63,4032,266305,782466,2130440,16531716]

set_option maxHeartbeats 0 in
theorem dead353 : fits 6 pool353 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool354 : List FTab := [0,63,266305,532610,1068996,2355720,16515072]

set_option maxHeartbeats 0 in
theorem dead354 : fits 6 pool354 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool355 : List FTab := [63,270273,782466,1065220,2130440,16515072,16777215]

set_option maxHeartbeats 0 in
theorem dead355 : fits 6 pool355 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool356 : List FTab := [63,270273,532610,1065220,2355720,16515072,16777215]

set_option maxHeartbeats 0 in
theorem dead356 : fits 6 pool356 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool357 : List FTab := [63,258048,270273,532610,1065220,16548360,16777215]

set_option maxHeartbeats 0 in
theorem dead357 : fits 6 pool357 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool358 : List FTab := [63,266305,782466,1068996,2130440,16515072,16777215]

set_option maxHeartbeats 0 in
theorem dead358 : fits 6 pool358 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool359 : List FTab := [63,4032,266305,782466,2130440,16531716,16777215]

set_option maxHeartbeats 0 in
theorem dead359 : fits 6 pool359 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool360 : List FTab := [63,266305,532610,1068996,2355720,16515072,16777215]

set_option maxHeartbeats 0 in
theorem dead360 : fits 6 pool360 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool361 : List FTab := [63,270273,782466,1065220,2130440,4260880,16515072]

set_option maxHeartbeats 0 in
theorem dead361 : fits 6 pool361 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool362 : List FTab := [63,270273,532610,1065220,2355720,4260880,16515072]

set_option maxHeartbeats 0 in
theorem dead362 : fits 6 pool362 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool363 : List FTab := [63,258048,270273,532610,1065220,4260880,16548360]

set_option maxHeartbeats 0 in
theorem dead363 : fits 6 pool363 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool364 : List FTab := [63,266305,782466,1068996,2130440,4260880,16515072]

set_option maxHeartbeats 0 in
theorem dead364 : fits 6 pool364 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool365 : List FTab := [63,4032,266305,782466,2130440,4260880,16531716]

set_option maxHeartbeats 0 in
theorem dead365 : fits 6 pool365 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool366 : List FTab := [63,266305,532610,1068996,2355720,4260880,16515072]

set_option maxHeartbeats 0 in
theorem dead366 : fits 6 pool366 = false :=
  replay_node (cs := [pool223]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead223])

def pool367 : List FTab := [63,258048,266305,532610,1068996,2130440,16581648]

set_option maxHeartbeats 0 in
theorem dead367 : fits 6 pool367 = false :=
  replay_node (cs := [pool223]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead223])

def pool368 : List FTab := [63,4032,266305,532610,1065220,2355720,16581648]

set_option maxHeartbeats 0 in
theorem dead368 : fits 6 pool368 = false :=
  replay_node (cs := [pool223]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead223])

def pool369 : List FTab := [63,258048,266305,532610,2130440,4263888,16531716]

set_option maxHeartbeats 0 in
theorem dead369 : fits 6 pool369 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool370 : List FTab := [63,4032,266305,532610,1065220,4453392,16548360]

set_option maxHeartbeats 0 in
theorem dead370 : fits 6 pool370 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool371 : List FTab := [63,270273,782466,1065220,2130440,8521760,16515072]

set_option maxHeartbeats 0 in
theorem dead371 : fits 6 pool371 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool372 : List FTab := [63,270273,532610,1065220,2355720,8521760,16515072]

set_option maxHeartbeats 0 in
theorem dead372 : fits 6 pool372 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool373 : List FTab := [63,258048,270273,532610,1065220,8521760,16548360]

set_option maxHeartbeats 0 in
theorem dead373 : fits 6 pool373 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool374 : List FTab := [63,266305,782466,1068996,2130440,8521760,16515072]

set_option maxHeartbeats 0 in
theorem dead374 : fits 6 pool374 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool375 : List FTab := [63,4032,266305,782466,2130440,8521760,16531716]

set_option maxHeartbeats 0 in
theorem dead375 : fits 6 pool375 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool376 : List FTab := [63,266305,532610,1068996,2355720,8521760,16515072]

set_option maxHeartbeats 0 in
theorem dead376 : fits 6 pool376 = false :=
  replay_node (cs := [pool224]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead224])

def pool377 : List FTab := [63,258048,266305,532610,1068996,2130440,16648224]

set_option maxHeartbeats 0 in
theorem dead377 : fits 6 pool377 = false :=
  replay_node (cs := [pool224]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead224])

def pool378 : List FTab := [63,4032,266305,532610,1065220,2355720,16648224]

set_option maxHeartbeats 0 in
theorem dead378 : fits 6 pool378 = false :=
  replay_node (cs := [pool224]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead224])

def pool379 : List FTab := [63,258048,266305,532610,2130440,8523744,16531716]

set_option maxHeartbeats 0 in
theorem dead379 : fits 6 pool379 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool380 : List FTab := [63,4032,266305,532610,1065220,8648736,16548360]

set_option maxHeartbeats 0 in
theorem dead380 : fits 6 pool380 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool381 : List FTab := [63,4095,258048,266305,532610,1065220,2130440,16515072]

set_option maxHeartbeats 0 in
theorem dead381 : fits 7 pool381 = false :=
  replay_node (cs := [pool225,pool226,pool227,pool228,pool229,pool230,pool231,pool232,pool233,pool234]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead225, dead226, dead227, dead228, dead229, dead230, dead231, dead232, dead233, dead234])

def pool382 : List FTab := [63,4032,258111,266305,532610,1065220,2130440,16515072]

set_option maxHeartbeats 0 in
theorem dead382 : fits 7 pool382 = false :=
  replay_node (cs := [pool225,pool235,pool236,pool237,pool238,pool239,pool240,pool241,pool242,pool243]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead225, dead235, dead236, dead237, dead238, dead239, dead240, dead241, dead242, dead243])

def pool383 : List FTab := [63,4032,258048,266367,532610,1065220,2130440,16515072]

set_option maxHeartbeats 0 in
theorem dead383 : fits 7 pool383 = false :=
  replay_node (cs := [pool235,pool226,pool244,pool245,pool246,pool247,pool248,pool249,pool250,pool251,pool252]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead235, dead226, dead244, dead245, dead246, dead247, dead248, dead249, dead250, dead251, dead252])

def pool384 : List FTab := [63,258048,270273,532610,1065220,2130440,16515072]

set_option maxHeartbeats 0 in
theorem dead384 : fits 7 pool384 = false :=
  replay_node (cs := [pool236,pool226,pool253,pool254,pool255,pool256,pool257,pool258,pool259,pool260,pool261,pool262,pool263,pool264,pool265,pool266,pool267,pool268,pool269,pool270]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead236, dead226, dead253, dead254, dead255, dead256, dead257, dead258, dead259, dead260, dead261, dead262, dead263, dead264, dead265, dead266, dead267, dead268, dead269, dead270])

def pool385 : List FTab := [63,258048,266305,270273,532610,1065220,2130440,16515072]

set_option maxHeartbeats 0 in
theorem dead385 : fits 7 pool385 = false :=
  replay_node (cs := [pool271,pool272,pool273,pool274,pool275,pool276]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead271, dead272, dead273, dead274, dead275, dead276])

def pool386 : List FTab := [63,4032,258048,270273,532610,1065220,2130440,16515072]

set_option maxHeartbeats 0 in
theorem dead386 : fits 7 pool386 = false :=
  replay_node (cs := [pool277,pool278,pool264,pool279,pool280]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead277, dead278, dead264, dead279, dead280])

def pool387 : List FTab := [63,4032,258048,266305,532671,1065220,2130440,16515072]

set_option maxHeartbeats 0 in
theorem dead387 : fits 7 pool387 = false :=
  replay_node (cs := [pool227,pool244,pool253,pool237,pool281,pool282,pool283,pool284,pool285,pool286,pool287]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead227, dead244, dead253, dead237, dead281, dead282, dead283, dead284, dead285, dead286, dead287])

def pool388 : List FTab := [63,4032,266305,782466,1065220,2130440,16515072]

set_option maxHeartbeats 0 in
theorem dead388 : fits 7 pool388 = false :=
  replay_node (cs := [pool228,pool245,pool254,pool271,pool277,pool237,pool288,pool289,pool290,pool291,pool292,pool293,pool294,pool295,pool296,pool297,pool298,pool299,pool300,pool301]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead228, dead245, dead254, dead271, dead277, dead237, dead288, dead289, dead290, dead291, dead292, dead293, dead294, dead295, dead296, dead297, dead298, dead299, dead300, dead301])

def pool389 : List FTab := [63,4032,266305,532610,782466,1065220,2130440,16515072]

set_option maxHeartbeats 0 in
theorem dead389 : fits 7 pool389 = false :=
  replay_node (cs := [pool255,pool302,pool303,pool304,pool305,pool306]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead255, dead302, dead303, dead304, dead305, dead306])

def pool390 : List FTab := [63,4032,258048,266305,782466,1065220,2130440,16515072]

set_option maxHeartbeats 0 in
theorem dead390 : fits 7 pool390 = false :=
  replay_node (cs := [pool256,pool307,pool293,pool308,pool309]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead256, dead307, dead293, dead308, dead309])

def pool391 : List FTab := [63,4032,258048,266305,532610,1065279,2130440,16515072]

set_option maxHeartbeats 0 in
theorem dead391 : fits 7 pool391 = false :=
  replay_node (cs := [pool238,pool246,pool257,pool281,pool288,pool229,pool310,pool311,pool312,pool313]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead238, dead246, dead257, dead281, dead288, dead229, dead310, dead311, dead312, dead313])

def pool392 : List FTab := [63,258048,266305,532610,1068996,2130440,16515072]

set_option maxHeartbeats 0 in
theorem dead392 : fits 7 pool392 = false :=
  replay_node (cs := [pool239,pool247,pool282,pool289,pool302,pool307,pool229,pool273,pool314,pool315,pool316,pool317,pool318,pool319,pool320,pool321]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead239, dead247, dead282, dead289, dead302, dead307, dead229, dead273, dead314, dead315, dead316, dead317, dead318, dead319, dead320, dead321])

def pool393 : List FTab := [63,258048,266305,532610,1065220,1068996,2130440,16515072]

set_option maxHeartbeats 0 in
theorem dead393 : fits 7 pool393 = false :=
  replay_node (cs := [pool290,pool322,pool323]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead290, dead322, dead323])

def pool394 : List FTab := [63,4032,258048,266305,532610,1068996,2130440,16515072]

set_option maxHeartbeats 0 in
theorem dead394 : fits 7 pool394 = false :=
  replay_node (cs := [pool278,pool291,pool319,pool324,pool325]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead278, dead291, dead319, dead324, dead325])

def pool395 : List FTab := [63,4032,16384,258048,266305,532610,2130440,16515072]

set_option maxHeartbeats 0 in
theorem dead395 : fits 7 pool395 = false :=
  replay_node (cs := [pool326,pool327,pool258,pool328,pool293,pool329,pool330,pool331]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead326, dead327, dead258, dead328, dead293, dead329, dead330, dead331])

def pool396 : List FTab := [63,4032,258048,266305,532610,1331525,2130440,16515072]

set_option maxHeartbeats 0 in
theorem dead396 : fits 7 pool396 = false :=
  replay_node (cs := [pool272,pool292,pool273,pool332,pool333,pool334]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead272, dead292, dead273, dead332, dead333, dead334])

def pool397 : List FTab := [63,4032,258048,266305,532610,1065220,2130495,16515072]

set_option maxHeartbeats 0 in
theorem dead397 : fits 7 pool397 = false :=
  replay_node (cs := [pool230,pool248,pool260,pool283,pool294,pool310,pool314,pool240,pool335,pool336]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead230, dead248, dead260, dead283, dead294, dead310, dead314, dead240, dead335, dead336])

def pool398 : List FTab := [63,512,4032,258048,266305,532610,1065220,16515072]

set_option maxHeartbeats 0 in
theorem dead398 : fits 7 pool398 = false :=
  replay_node (cs := [pool337,pool338,pool264,pool339,pool295,pool319,pool340,pool341]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead337, dead338, dead264, dead339, dead295, dead319, dead340, dead341])

def pool399 : List FTab := [63,4032,266305,532610,1065220,2355720,16515072]

set_option maxHeartbeats 0 in
theorem dead399 : fits 7 pool399 = false :=
  replay_node (cs := [pool231,pool249,pool261,pool274,pool279,pool284,pool311,pool315,pool322,pool324,pool333,pool240,pool304,pool329,pool342,pool343]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead231, dead249, dead261, dead274, dead279, dead284, dead311, dead315, dead322, dead324, dead333, dead240, dead304, dead329, dead342, dead343])

def pool400 : List FTab := [63,4032,266305,532610,1065220,2130440,2355720,16515072]

set_option maxHeartbeats 0 in
theorem dead400 : fits 7 pool400 = false :=
  replay_node (cs := [pool262,pool316,pool344]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead262, dead316, dead344])

def pool401 : List FTab := [63,4032,258048,266305,532610,1065220,2355720,16515072]

set_option maxHeartbeats 0 in
theorem dead401 : fits 7 pool401 = false :=
  replay_node (cs := [pool263,pool308,pool317,pool329,pool345]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead263, dead308, dead317, dead329, dead345])

def pool402 : List FTab := [63,4032,258048,266305,532610,1065220,2663050,16515072]

set_option maxHeartbeats 0 in
theorem dead402 : fits 7 pool402 = false :=
  replay_node (cs := [pool265,pool303,pool318,pool346,pool304,pool347]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead265, dead303, dead318, dead346, dead304, dead347])

def pool403 : List FTab := [63,4032,258048,266305,532610,1065220,2130440,16515135]

set_option maxHeartbeats 0 in
theorem dead403 : fits 7 pool403 = false :=
  replay_node (cs := [pool232,pool241,pool250,pool266,pool285,pool297,pool320,pool342,pool312,pool336]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead232, dead241, dead250, dead266, dead285, dead297, dead320, dead342, dead312, dead336])

def pool404 : List FTab := [63,4032,258048,266305,532610,2130440,16531716]

set_option maxHeartbeats 0 in
theorem dead404 : fits 7 pool404 = false :=
  replay_node (cs := [pool233,pool242,pool251,pool275,pool286,pool298,pool305,pool309,pool335,pool341,pool345,pool347,pool312]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead233, dead242, dead251, dead275, dead286, dead298, dead305, dead309, dead335, dead341, dead345, dead347, dead312])

def pool405 : List FTab := [63,4032,258048,266305,532610,2130440,16515072,16531716]

set_option maxHeartbeats 0 in
theorem dead405 : fits 7 pool405 = false :=
  replay_node (cs := [pool267,pool299,pool348]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead267, dead299, dead348])

def pool406 : List FTab := [63,4032,258048,266305,532610,1065220,2130440,16531716]

set_option maxHeartbeats 0 in
theorem dead406 : fits 7 pool406 = false :=
  replay_node (cs := [pool300,pool323,pool343]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead300, dead323, dead343])

def pool407 : List FTab := [63,4032,258048,266305,532610,1065220,16548360]

set_option maxHeartbeats 0 in
theorem dead407 : fits 7 pool407 = false :=
  replay_node (cs := [pool234,pool243,pool252,pool268,pool276,pool280,pool287,pool306,pool313,pool325,pool331,pool334,pool336]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead234, dead243, dead252, dead268, dead276, dead280, dead287, dead306, dead313, dead325, dead331, dead334, dead336])

def pool408 : List FTab := [63,4032,258048,266305,532610,1065220,16515072,16548360]

set_option maxHeartbeats 0 in
theorem dead408 : fits 7 pool408 = false :=
  replay_node (cs := [pool269,pool301,pool348]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead269, dead301, dead348])

def pool409 : List FTab := [63,4032,258048,266305,532610,1065220,2130440,16548360]

set_option maxHeartbeats 0 in
theorem dead409 : fits 7 pool409 = false :=
  replay_node (cs := [pool270,pool321,pool344]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead270, dead321, dead344])

def pool410 : List FTab := [0,63,258048,270273,532610,1065220,2130440,16515072]

set_option maxHeartbeats 0 in
theorem dead410 : fits 7 pool410 = false :=
  replay_node (cs := [pool349,pool350,pool351]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead349, dead350, dead351])

def pool411 : List FTab := [0,63,4032,266305,782466,1065220,2130440,16515072]

set_option maxHeartbeats 0 in
theorem dead411 : fits 7 pool411 = false :=
  replay_node (cs := [pool349,pool352,pool353]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead349, dead352, dead353])

def pool412 : List FTab := [0,63,258048,266305,532610,1068996,2130440,16515072]

set_option maxHeartbeats 0 in
theorem dead412 : fits 7 pool412 = false :=
  replay_node (cs := [pool352,pool354]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead352, dead354])

def pool413 : List FTab := [0,63,4032,266305,532610,1065220,2355720,16515072]

set_option maxHeartbeats 0 in
theorem dead413 : fits 7 pool413 = false :=
  replay_node (cs := [pool350,pool354]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead350, dead354])

def pool414 : List FTab := [0,63,4032,258048,266305,532610,2130440,16531716]

set_option maxHeartbeats 0 in
theorem dead414 : fits 7 pool414 = false :=
  replay_node (cs := [pool353]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead353])

def pool415 : List FTab := [0,63,4032,258048,266305,532610,1065220,16548360]

set_option maxHeartbeats 0 in
theorem dead415 : fits 7 pool415 = false :=
  replay_node (cs := [pool351]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead351])

def pool416 : List FTab := [63,258048,270273,532610,1065220,2130440,16515072,16777215]

set_option maxHeartbeats 0 in
theorem dead416 : fits 7 pool416 = false :=
  replay_node (cs := [pool355,pool356,pool357]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead355, dead356, dead357])

def pool417 : List FTab := [63,4032,266305,782466,1065220,2130440,16515072,16777215]

set_option maxHeartbeats 0 in
theorem dead417 : fits 7 pool417 = false :=
  replay_node (cs := [pool355,pool358,pool359]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead355, dead358, dead359])

def pool418 : List FTab := [63,258048,266305,532610,1068996,2130440,16515072,16777215]

set_option maxHeartbeats 0 in
theorem dead418 : fits 7 pool418 = false :=
  replay_node (cs := [pool358,pool360]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead358, dead360])

def pool419 : List FTab := [63,4032,266305,532610,1065220,2355720,16515072,16777215]

set_option maxHeartbeats 0 in
theorem dead419 : fits 7 pool419 = false :=
  replay_node (cs := [pool356,pool360]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead356, dead360])

def pool420 : List FTab := [63,4032,258048,266305,532610,2130440,16531716,16777215]

set_option maxHeartbeats 0 in
theorem dead420 : fits 7 pool420 = false :=
  replay_node (cs := [pool359]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead359])

def pool421 : List FTab := [63,4032,258048,266305,532610,1065220,16548360,16777215]

set_option maxHeartbeats 0 in
theorem dead421 : fits 7 pool421 = false :=
  replay_node (cs := [pool357]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead357])

def pool422 : List FTab := [63,258048,270273,532610,1065220,2130440,4260880,16515072]

set_option maxHeartbeats 0 in
theorem dead422 : fits 7 pool422 = false :=
  replay_node (cs := [pool361,pool362,pool363]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead361, dead362, dead363])

def pool423 : List FTab := [63,4032,266305,782466,1065220,2130440,4260880,16515072]

set_option maxHeartbeats 0 in
theorem dead423 : fits 7 pool423 = false :=
  replay_node (cs := [pool361,pool364,pool365]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead361, dead364, dead365])

def pool424 : List FTab := [63,258048,266305,532610,1068996,2130440,4260880,16515072]

set_option maxHeartbeats 0 in
theorem dead424 : fits 7 pool424 = false :=
  replay_node (cs := [pool364,pool366,pool367]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead364, dead366, dead367])

def pool425 : List FTab := [63,4032,266305,532610,1065220,2355720,4260880,16515072]

set_option maxHeartbeats 0 in
theorem dead425 : fits 7 pool425 = false :=
  replay_node (cs := [pool362,pool366,pool368]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead362, dead366, dead368])

def pool426 : List FTab := [63,258048,266305,532610,1065220,2130440,4263888,16515072]

set_option maxHeartbeats 0 in
theorem dead426 : fits 7 pool426 = false :=
  replay_node (cs := [pool369]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead369])

def pool427 : List FTab := [63,4032,266305,532610,1065220,2130440,4453392,16515072]

set_option maxHeartbeats 0 in
theorem dead427 : fits 7 pool427 = false :=
  replay_node (cs := [pool370]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead370])

def pool428 : List FTab := [63,4032,258048,266305,532610,2130440,4260880,16531716]

set_option maxHeartbeats 0 in
theorem dead428 : fits 7 pool428 = false :=
  replay_node (cs := [pool365,pool369]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead365, dead369])

def pool429 : List FTab := [63,4032,258048,266305,532610,1065220,4260880,16548360]

set_option maxHeartbeats 0 in
theorem dead429 : fits 7 pool429 = false :=
  replay_node (cs := [pool363,pool370]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead363, dead370])

def pool430 : List FTab := [63,4032,258048,266305,532610,1065220,2130440,16581648]

set_option maxHeartbeats 0 in
theorem dead430 : fits 7 pool430 = false :=
  replay_node (cs := [pool367,pool368]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead367, dead368])

def pool431 : List FTab := [63,258048,270273,532610,1065220,2130440,8521760,16515072]

set_option maxHeartbeats 0 in
theorem dead431 : fits 7 pool431 = false :=
  replay_node (cs := [pool371,pool372,pool373]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead371, dead372, dead373])

def pool432 : List FTab := [63,4032,266305,782466,1065220,2130440,8521760,16515072]

set_option maxHeartbeats 0 in
theorem dead432 : fits 7 pool432 = false :=
  replay_node (cs := [pool371,pool374,pool375]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead371, dead374, dead375])

def pool433 : List FTab := [63,258048,266305,532610,1068996,2130440,8521760,16515072]

set_option maxHeartbeats 0 in
theorem dead433 : fits 7 pool433 = false :=
  replay_node (cs := [pool374,pool376,pool377]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead374, dead376, dead377])

def pool434 : List FTab := [63,4032,266305,532610,1065220,2355720,8521760,16515072]

set_option maxHeartbeats 0 in
theorem dead434 : fits 7 pool434 = false :=
  replay_node (cs := [pool372,pool376,pool378]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead372, dead376, dead378])

def pool435 : List FTab := [63,258048,266305,532610,1065220,2130440,8523744,16515072]

set_option maxHeartbeats 0 in
theorem dead435 : fits 7 pool435 = false :=
  replay_node (cs := [pool379]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead379])

def pool436 : List FTab := [63,4032,266305,532610,1065220,2130440,8648736,16515072]

set_option maxHeartbeats 0 in
theorem dead436 : fits 7 pool436 = false :=
  replay_node (cs := [pool380]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead380])

def pool437 : List FTab := [63,4032,258048,266305,532610,2130440,8521760,16531716]

set_option maxHeartbeats 0 in
theorem dead437 : fits 7 pool437 = false :=
  replay_node (cs := [pool375,pool379]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead375, dead379])

def pool438 : List FTab := [63,4032,258048,266305,532610,1065220,8521760,16548360]

set_option maxHeartbeats 0 in
theorem dead438 : fits 7 pool438 = false :=
  replay_node (cs := [pool373,pool380]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead373, dead380])

def pool439 : List FTab := [63,4032,258048,266305,532610,1065220,2130440,16648224]

set_option maxHeartbeats 0 in
theorem dead439 : fits 7 pool439 = false :=
  replay_node (cs := [pool377,pool378]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead377, dead378])

def pool440 : List FTab := [63,4032,258048,266305,532610,1065220,2130440,16515072]

set_option maxHeartbeats 0 in
theorem dead440 : fits 8 pool440 = false :=
  replay_node (cs := [pool381,pool382,pool383,pool384,pool385,pool386,pool387,pool388,pool389,pool390,pool391,pool392,pool393,pool394,pool395,pool396,pool397,pool398,pool399,pool400,pool401,pool402,pool403,pool404,pool405,pool406,pool407,pool408,pool409]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead381, dead382, dead383, dead384, dead385, dead386, dead387, dead388, dead389, dead390, dead391, dead392, dead393, dead394, dead395, dead396, dead397, dead398, dead399, dead400, dead401, dead402, dead403, dead404, dead405, dead406, dead407, dead408, dead409])

def pool441 : List FTab := [0,63,4032,258048,266305,532610,1065220,2130440,16515072]

set_option maxHeartbeats 0 in
theorem dead441 : fits 8 pool441 = false :=
  replay_node (cs := [pool410,pool411,pool412,pool413,pool414,pool415]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead410, dead411, dead412, dead413, dead414, dead415])

def pool442 : List FTab := [63,4032,258048,266305,532610,1065220,2130440,16515072,16777215]

set_option maxHeartbeats 0 in
theorem dead442 : fits 8 pool442 = false :=
  replay_node (cs := [pool416,pool417,pool418,pool419,pool420,pool421]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead416, dead417, dead418, dead419, dead420, dead421])

def pool443 : List FTab := [63,4032,258048,266305,532610,1065220,2130440,4260880,16515072]

set_option maxHeartbeats 0 in
theorem dead443 : fits 8 pool443 = false :=
  replay_node (cs := [pool422,pool423,pool424,pool425,pool426,pool427,pool428,pool429,pool430]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead422, dead423, dead424, dead425, dead426, dead427, dead428, dead429, dead430])

def pool444 : List FTab := [63,4032,258048,266305,532610,1065220,2130440,8521760,16515072]

set_option maxHeartbeats 0 in
theorem dead444 : fits 8 pool444 = false :=
  replay_node (cs := [pool431,pool432,pool433,pool434,pool435,pool436,pool437,pool438,pool439]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead431, dead432, dead433, dead434, dead435, dead436, dead437, dead438, dead439])

theorem root_misses : ∀ xs ∈ rootLists, fits 8 xs = false := by
  change ∀ xs ∈ [pool440,pool441,pool443,pool444,pool442], fits 8 xs = false
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true,
    dead440, dead441, dead442, dead443, dead444]

theorem obstruction : ¬ PEqualNP.Represents.RepSizeAtMost
    (fun (u : Fin 4) (v : Fin 6) => (807615 : Nat).testBit (6*u.val + v.val)) 8 := by
  intro h
  obtain ⟨A,sub,hl⟩ := exact_to_live h
  obtain ⟨xs,hxs,nd,he⟩ := five_roots sub hl
  have hit := live_runs (fun _ _ h => live_fsep h)
    (fun _ _ _ _ _ _ hn ha hd hf hnxt => fstep_complete hn ha hd hf hnxt)
    8 8 xs (he ▸ hl) nd (by decide)
  exact Bool.noConfusion ((root_misses xs hxs).symm.trans hit)

end PEqualNP.Outside.L_meta_54283_not

theorem PEqualNP.Outside.L_meta_54283_not : ¬ (PEqualNP.Represents.RepSizeAtMost (fun (u : Fin 4) (v : Fin 6) => (807615 : ℕ).testBit (6 * u.val + v.val)) 8) :=
  PEqualNP.Outside.L_meta_54283_not.obstruction
