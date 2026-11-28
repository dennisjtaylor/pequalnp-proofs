import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_54108_not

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
    (fun (u : Fin 4) (v : Fin 6) => (1881599 : Nat).testBit (6*u.val + v.val)) 8) :
    ∃ n ≤ 8, path n pins 1881599 := by
  obtain ⟨C, hmono, hsize, hrep⟩ := h
  refine ⟨C.gates.length, hsize, simulation C.gates pins C.output 1881599 hmono ?_⟩
  intro k
  rw [pins_bits]
  exact (hrep (row k) (col k)).trans (by
    have aux : ∀ q : Fin 24,
        (1881599 : Nat).testBit (6 * (row q).val + (col q).val) = outBit q 1881599 := by decide
    exact aux k)

def live : Nat → Finset Table → Prop
  | 0, A => A = {1881599}
  | k+1, A => live k A ∨ ∃ l r : Table, ∃ o : Bool, ∃ keep : Finset Table,
      A = insert l (insert r keep) ∧ l ≠ r ∧ con o l r ∉ A ∧ live k (insert (con o l r) keep)

def avail (s : List Table) : Finset Table := insert 0 (insert (BitVec.allOnes 24) s.toFinset)

theorem mem_avail {s : List Table} {x : Table} : x ∈ avail s ↔ legal s x := by
  simp [avail, legal, or_comm, or_assoc, or_left_comm]

theorem avail_snoc (s : List Table) (x : Table) : avail (s ++ [x]) = insert x (avail s) := by
  ext z
  simp [avail, or_assoc, or_left_comm, or_comm]

theorem backward_live (k : Nat) (s : List Table) (h : path k s 1881599) :
    ∃ A ⊆ avail s, live k A := by
  induction k generalizing s with
  | zero => exact ⟨{1881599}, Finset.singleton_subset_iff.mpr (mem_avail.mpr h), rfl⟩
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
  | zero => change A = {1881599} at h; simp [h]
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
    (fun (u : Fin 4) (v : Fin 6) => (1881599 : Nat).testBit (6*u.val + v.val)) 8) :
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

def ftarget : FTab := 1881599
def fbase : List FTab :=
  [0, 16777215, 63, 4032, 258048, 16515072, 266305, 532610, 1065220,
    2130440, 4260880, 8521760]

def fgate (o : Bool) (a b : FTab) : FTab := if o then a ||| b else a &&& b

def fpos : List Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 12, 13, 15, 18, 19, 20]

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
    (hA : ∀ x ∈ A, outBit p x ≤ outBit q x) : outBit p 1881599 ≤ outBit q 1881599 := by
  induction k generalizing A with
  | zero =>
    change A = {1881599} at h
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
    Separates A 1881599 := by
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

theorem fsep_iff (xs : List Table) : fsep xs = true ↔ Separates xs.toFinset 1881599 := by
  have pSpec : ∀ p : Fin 24, p.val ∈ fpos ↔ outBit p 1881599 = true := by decide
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
    have h0 : xs.toFinset = {1881599} := h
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

def witnesses : List (Table × Fin 24 × Fin 24) := [(63, 2, 14), (4032, 8, 14), (258048, 15, 9), (266305, 6, 9), (532610, 7, 9), (1065220, 8, 9), (2130440, 15, 14), (4260880, 10, 9), (16515072, 20, 14)]

theorem forced_root {A : Finset Table} (sub : A ⊆ avail pins) (hl : live 8 A) :
    mustList.toFinset ⊆ A := by
  have check : witnesses.all (fun v => outBit v.2.1 1881599 && !outBit v.2.2 1881599 &&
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

theorem unique_root {A : Finset Table} (sub : A ⊆ avail pins) (hl : live 8 A) :
    mustList.toFinset = A := by
  apply Finset.eq_of_subset_of_card_le (forced_root sub hl)
  have card : mustList.toFinset.card = 8 + 1 := by decide
  rw [card]
  exact live_card 8 A hl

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

-- 4x6 mask 1881599, budget 8.
example : ftarget = (1881599 : FTab) := by decide
example : fpos = [0,1,2,3,4,5,6,7,8,10,12,13,15,18,19,20] := by decide

def pool0 : List FTab := [4032,831743,1065220,16581648]

set_option maxHeartbeats 0 in
theorem dead0 : fits 3 pool0 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool1 : List FTab := [63,4032,831683,1065220,16581648]

set_option maxHeartbeats 0 in
theorem dead1 : fits 4 pool1 = false :=
  replay_node (cs := [pool0]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead0])

def pool2 : List FTab := [4032,32768,798975,1065220,16581648]

set_option maxHeartbeats 0 in
theorem dead2 : fits 4 pool2 = false :=
  replay_node (cs := [pool0]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead0])

def pool3 : List FTab := [4032,32831,798915,1065220,16581648]

set_option maxHeartbeats 0 in
theorem dead3 : fits 4 pool3 = false :=
  replay_node (cs := [pool0]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead0])

def pool4 : List FTab := [4032,266305,565439,1065220,16581648]

set_option maxHeartbeats 0 in
theorem dead4 : fits 4 pool4 = false :=
  replay_node (cs := [pool0]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead0])

def pool5 : List FTab := [4032,266367,565378,1065220,16581648]

set_option maxHeartbeats 0 in
theorem dead5 : fits 4 pool5 = false :=
  replay_node (cs := [pool0]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead0])

def pool6 : List FTab := [4032,299073,532671,1065220,16581648]

set_option maxHeartbeats 0 in
theorem dead6 : fits 4 pool6 = false :=
  replay_node (cs := [pool0]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead0])

def pool7 : List FTab := [4032,299135,532610,1065220,16581648]

set_option maxHeartbeats 0 in
theorem dead7 : fits 4 pool7 = false :=
  replay_node (cs := [pool0]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead0])

def pool8 : List FTab := [4032,798975,1306884,4260880,16548360]

set_option maxHeartbeats 0 in
theorem dead8 : fits 4 pool8 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool9 : List FTab := [4032,831743,1065220,4260880,16515072]

set_option maxHeartbeats 0 in
theorem dead9 : fits 4 pool9 = false :=
  replay_node (cs := [pool0]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead0])

def pool10 : List FTab := [798975,1065220,2133960,4453392,16515072]

set_option maxHeartbeats 0 in
theorem dead10 : fits 4 pool10 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool11 : List FTab := [798975,1306884,2133960,4260880,16515072]

set_option maxHeartbeats 0 in
theorem dead11 : fits 4 pool11 = false :=
  replay_node (cs := []) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons])

def pool12 : List FTab := [63,4032,32768,798915,1065220,16581648]

set_option maxHeartbeats 0 in
theorem dead12 : fits 5 pool12 = false :=
  replay_node (cs := [pool1,pool2,pool3]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead1, dead2, dead3])

def pool13 : List FTab := [63,4032,266305,565378,1065220,16581648]

set_option maxHeartbeats 0 in
theorem dead13 : fits 5 pool13 = false :=
  replay_node (cs := [pool1,pool4,pool5]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead1, dead4, dead5])

def pool14 : List FTab := [63,4032,299073,532610,1065220,16581648]

set_option maxHeartbeats 0 in
theorem dead14 : fits 5 pool14 = false :=
  replay_node (cs := [pool1,pool6,pool7]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead1, dead6, dead7])

def pool15 : List FTab := [63,4032,798915,1306884,4260880,16548360]

set_option maxHeartbeats 0 in
theorem dead15 : fits 5 pool15 = false :=
  replay_node (cs := [pool8]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead8])

def pool16 : List FTab := [63,4032,831683,1065220,4260880,16515072]

set_option maxHeartbeats 0 in
theorem dead16 : fits 5 pool16 = false :=
  replay_node (cs := [pool1,pool9]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead1, dead9])

def pool17 : List FTab := [63,798915,1065220,2133960,4453392,16515072]

set_option maxHeartbeats 0 in
theorem dead17 : fits 5 pool17 = false :=
  replay_node (cs := [pool10]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead10])

def pool18 : List FTab := [63,798915,1306884,2133960,4260880,16515072]

set_option maxHeartbeats 0 in
theorem dead18 : fits 5 pool18 = false :=
  replay_node (cs := [pool11]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead11])

def pool19 : List FTab := [4032,32768,266305,532671,1065220,16581648]

set_option maxHeartbeats 0 in
theorem dead19 : fits 5 pool19 = false :=
  replay_node (cs := [pool2,pool4,pool6]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead2, dead4, dead6])

def pool20 : List FTab := [4032,32768,266367,532610,1065220,16581648]

set_option maxHeartbeats 0 in
theorem dead20 : fits 5 pool20 = false :=
  replay_node (cs := [pool2,pool5,pool7]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead2, dead5, dead7])

def pool21 : List FTab := [4032,32768,798975,1065220,4260880,16515072]

set_option maxHeartbeats 0 in
theorem dead21 : fits 5 pool21 = false :=
  replay_node (cs := [pool2,pool9]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead2, dead9])

def pool22 : List FTab := [4032,32831,266305,532610,1065220,16581648]

set_option maxHeartbeats 0 in
theorem dead22 : fits 5 pool22 = false :=
  replay_node (cs := [pool3,pool4,pool7]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead3, dead4, dead7])

def pool23 : List FTab := [4032,32831,798915,1065220,4260880,16515072]

set_option maxHeartbeats 0 in
theorem dead23 : fits 5 pool23 = false :=
  replay_node (cs := [pool3,pool9]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead3, dead9])

def pool24 : List FTab := [4032,258048,798975,1065220,2130440,16581648]

set_option maxHeartbeats 0 in
theorem dead24 : fits 5 pool24 = false :=
  replay_node (cs := [pool2]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead2])

def pool25 : List FTab := [4032,258048,798975,1065220,4260880,16548360]

set_option maxHeartbeats 0 in
theorem dead25 : fits 5 pool25 = false :=
  replay_node (cs := [pool8]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead8])

def pool26 : List FTab := [4032,266305,532671,1306884,4260880,16548360]

set_option maxHeartbeats 0 in
theorem dead26 : fits 5 pool26 = false :=
  replay_node (cs := [pool8]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead8])

def pool27 : List FTab := [4032,266305,565439,1065220,4260880,16515072]

set_option maxHeartbeats 0 in
theorem dead27 : fits 5 pool27 = false :=
  replay_node (cs := [pool4,pool9]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead4, dead9])

def pool28 : List FTab := [4032,266367,532610,1306884,4260880,16548360]

set_option maxHeartbeats 0 in
theorem dead28 : fits 5 pool28 = false :=
  replay_node (cs := [pool8]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead8])

def pool29 : List FTab := [4032,266367,565378,1065220,4260880,16515072]

set_option maxHeartbeats 0 in
theorem dead29 : fits 5 pool29 = false :=
  replay_node (cs := [pool5,pool9]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead5, dead9])

def pool30 : List FTab := [4032,299073,532671,1065220,4260880,16515072]

set_option maxHeartbeats 0 in
theorem dead30 : fits 5 pool30 = false :=
  replay_node (cs := [pool6,pool9]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead6, dead9])

def pool31 : List FTab := [4032,299135,532610,1065220,4260880,16515072]

set_option maxHeartbeats 0 in
theorem dead31 : fits 5 pool31 = false :=
  replay_node (cs := [pool7,pool9]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead7, dead9])

def pool32 : List FTab := [4032,798975,1065220,2130440,4453392,16515072]

set_option maxHeartbeats 0 in
theorem dead32 : fits 5 pool32 = false :=
  replay_node (cs := [pool10]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead10])

def pool33 : List FTab := [4032,798975,1306884,2130440,4260880,16515072]

set_option maxHeartbeats 0 in
theorem dead33 : fits 5 pool33 = false :=
  replay_node (cs := [pool8,pool11]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead8, dead11])

def pool34 : List FTab := [258048,798975,1065220,2133960,4260880,16515072]

set_option maxHeartbeats 0 in
theorem dead34 : fits 5 pool34 = false :=
  replay_node (cs := [pool10,pool11]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead10, dead11])

def pool35 : List FTab := [266305,532671,1065220,2133960,4453392,16515072]

set_option maxHeartbeats 0 in
theorem dead35 : fits 5 pool35 = false :=
  replay_node (cs := [pool10]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead10])

def pool36 : List FTab := [266305,532671,1306884,2133960,4260880,16515072]

set_option maxHeartbeats 0 in
theorem dead36 : fits 5 pool36 = false :=
  replay_node (cs := [pool11]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead11])

def pool37 : List FTab := [266367,532610,1065220,2133960,4453392,16515072]

set_option maxHeartbeats 0 in
theorem dead37 : fits 5 pool37 = false :=
  replay_node (cs := [pool10]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead10])

def pool38 : List FTab := [266367,532610,1306884,2133960,4260880,16515072]

set_option maxHeartbeats 0 in
theorem dead38 : fits 5 pool38 = false :=
  replay_node (cs := [pool11]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead11])

def pool39 : List FTab := [63,4032,32768,266305,532610,1065220,16581648]

set_option maxHeartbeats 0 in
theorem dead39 : fits 6 pool39 = false :=
  replay_node (cs := [pool12,pool13,pool14,pool19,pool20,pool22]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead12, dead13, dead14, dead19, dead20, dead22])

def pool40 : List FTab := [63,4032,32768,798915,1065220,4260880,16515072]

set_option maxHeartbeats 0 in
theorem dead40 : fits 6 pool40 = false :=
  replay_node (cs := [pool12,pool16,pool21,pool23]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead12, dead16, dead21, dead23])

def pool41 : List FTab := [63,4032,258048,798915,1065220,2130440,16581648]

set_option maxHeartbeats 0 in
theorem dead41 : fits 6 pool41 = false :=
  replay_node (cs := [pool12,pool24]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead12, dead24])

def pool42 : List FTab := [63,4032,258048,798915,1065220,4260880,16548360]

set_option maxHeartbeats 0 in
theorem dead42 : fits 6 pool42 = false :=
  replay_node (cs := [pool15,pool25]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead15, dead25])

def pool43 : List FTab := [63,4032,266305,532610,1306884,4260880,16548360]

set_option maxHeartbeats 0 in
theorem dead43 : fits 6 pool43 = false :=
  replay_node (cs := [pool15,pool26,pool28]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead15, dead26, dead28])

def pool44 : List FTab := [63,4032,266305,565378,1065220,4260880,16515072]

set_option maxHeartbeats 0 in
theorem dead44 : fits 6 pool44 = false :=
  replay_node (cs := [pool13,pool16,pool27,pool29]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead13, dead16, dead27, dead29])

def pool45 : List FTab := [63,4032,299073,532610,1065220,4260880,16515072]

set_option maxHeartbeats 0 in
theorem dead45 : fits 6 pool45 = false :=
  replay_node (cs := [pool14,pool16,pool30,pool31]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead14, dead16, dead30, dead31])

def pool46 : List FTab := [63,4032,798915,1065220,2130440,4453392,16515072]

set_option maxHeartbeats 0 in
theorem dead46 : fits 6 pool46 = false :=
  replay_node (cs := [pool17,pool32]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead17, dead32])

def pool47 : List FTab := [63,4032,798915,1306884,2130440,4260880,16515072]

set_option maxHeartbeats 0 in
theorem dead47 : fits 6 pool47 = false :=
  replay_node (cs := [pool15,pool18,pool33]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead15, dead18, dead33])

def pool48 : List FTab := [63,258048,798915,1065220,2133960,4260880,16515072]

set_option maxHeartbeats 0 in
theorem dead48 : fits 6 pool48 = false :=
  replay_node (cs := [pool17,pool18,pool34]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead17, dead18, dead34])

def pool49 : List FTab := [63,266305,532610,1065220,2133960,4453392,16515072]

set_option maxHeartbeats 0 in
theorem dead49 : fits 6 pool49 = false :=
  replay_node (cs := [pool17,pool35,pool37]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead17, dead35, dead37])

def pool50 : List FTab := [63,266305,532610,1306884,2133960,4260880,16515072]

set_option maxHeartbeats 0 in
theorem dead50 : fits 6 pool50 = false :=
  replay_node (cs := [pool18,pool36,pool38]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead18, dead36, dead38])

def pool51 : List FTab := [4032,32768,266305,532671,1065220,4260880,16515072]

set_option maxHeartbeats 0 in
theorem dead51 : fits 6 pool51 = false :=
  replay_node (cs := [pool19,pool21,pool27,pool30]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead19, dead21, dead27, dead30])

def pool52 : List FTab := [4032,32768,266367,532610,1065220,4260880,16515072]

set_option maxHeartbeats 0 in
theorem dead52 : fits 6 pool52 = false :=
  replay_node (cs := [pool20,pool21,pool29,pool31]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead20, dead21, dead29, dead31])

def pool53 : List FTab := [4032,32831,266305,532610,1065220,4260880,16515072]

set_option maxHeartbeats 0 in
theorem dead53 : fits 6 pool53 = false :=
  replay_node (cs := [pool22,pool23,pool27,pool31]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead22, dead23, dead27, dead31])

def pool54 : List FTab := [4032,258048,266305,532671,1065220,2130440,16581648]

set_option maxHeartbeats 0 in
theorem dead54 : fits 6 pool54 = false :=
  replay_node (cs := [pool19,pool24]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead19, dead24])

def pool55 : List FTab := [4032,258048,266305,532671,1065220,4260880,16548360]

set_option maxHeartbeats 0 in
theorem dead55 : fits 6 pool55 = false :=
  replay_node (cs := [pool25,pool26]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead25, dead26])

def pool56 : List FTab := [4032,258048,266367,532610,1065220,2130440,16581648]

set_option maxHeartbeats 0 in
theorem dead56 : fits 6 pool56 = false :=
  replay_node (cs := [pool20,pool24]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead20, dead24])

def pool57 : List FTab := [4032,258048,266367,532610,1065220,4260880,16548360]

set_option maxHeartbeats 0 in
theorem dead57 : fits 6 pool57 = false :=
  replay_node (cs := [pool25,pool28]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead25, dead28])

def pool58 : List FTab := [4032,258048,798975,1065220,2130440,4260880,16515072]

set_option maxHeartbeats 0 in
theorem dead58 : fits 6 pool58 = false :=
  replay_node (cs := [pool21,pool24,pool25,pool32,pool33,pool34]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead21, dead24, dead25, dead32, dead33, dead34])

def pool59 : List FTab := [4032,266305,532671,1065220,2130440,4453392,16515072]

set_option maxHeartbeats 0 in
theorem dead59 : fits 6 pool59 = false :=
  replay_node (cs := [pool32,pool35]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead32, dead35])

def pool60 : List FTab := [4032,266305,532671,1306884,2130440,4260880,16515072]

set_option maxHeartbeats 0 in
theorem dead60 : fits 6 pool60 = false :=
  replay_node (cs := [pool26,pool33,pool36]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead26, dead33, dead36])

def pool61 : List FTab := [4032,266367,532610,1065220,2130440,4453392,16515072]

set_option maxHeartbeats 0 in
theorem dead61 : fits 6 pool61 = false :=
  replay_node (cs := [pool32,pool37]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead32, dead37])

def pool62 : List FTab := [4032,266367,532610,1306884,2130440,4260880,16515072]

set_option maxHeartbeats 0 in
theorem dead62 : fits 6 pool62 = false :=
  replay_node (cs := [pool28,pool33,pool38]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead28, dead33, dead38])

def pool63 : List FTab := [258048,266305,532671,1065220,2133960,4260880,16515072]

set_option maxHeartbeats 0 in
theorem dead63 : fits 6 pool63 = false :=
  replay_node (cs := [pool34,pool35,pool36]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead34, dead35, dead36])

def pool64 : List FTab := [258048,266367,532610,1065220,2133960,4260880,16515072]

set_option maxHeartbeats 0 in
theorem dead64 : fits 6 pool64 = false :=
  replay_node (cs := [pool34,pool37,pool38]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead34, dead37, dead38])

def pool65 : List FTab := [63,4032,32768,266305,532610,1065220,4260880,16515072]

set_option maxHeartbeats 0 in
theorem dead65 : fits 7 pool65 = false :=
  replay_node (cs := [pool39,pool40,pool44,pool45,pool51,pool52,pool53]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead39, dead40, dead44, dead45, dead51, dead52, dead53])

def pool66 : List FTab := [63,4032,258048,266305,532610,1065220,2130440,16581648]

set_option maxHeartbeats 0 in
theorem dead66 : fits 7 pool66 = false :=
  replay_node (cs := [pool39,pool41,pool54,pool56]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead39, dead41, dead54, dead56])

def pool67 : List FTab := [63,4032,258048,266305,532610,1065220,4260880,16548360]

set_option maxHeartbeats 0 in
theorem dead67 : fits 7 pool67 = false :=
  replay_node (cs := [pool42,pool43,pool55,pool57]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead42, dead43, dead55, dead57])

def pool68 : List FTab := [63,4032,258048,798915,1065220,2130440,4260880,16515072]

set_option maxHeartbeats 0 in
theorem dead68 : fits 7 pool68 = false :=
  replay_node (cs := [pool40,pool41,pool42,pool46,pool47,pool48,pool58]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead40, dead41, dead42, dead46, dead47, dead48, dead58])

def pool69 : List FTab := [63,4032,266305,532610,1065220,2130440,4453392,16515072]

set_option maxHeartbeats 0 in
theorem dead69 : fits 7 pool69 = false :=
  replay_node (cs := [pool46,pool49,pool59,pool61]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead46, dead49, dead59, dead61])

def pool70 : List FTab := [63,4032,266305,532610,1306884,2130440,4260880,16515072]

set_option maxHeartbeats 0 in
theorem dead70 : fits 7 pool70 = false :=
  replay_node (cs := [pool43,pool47,pool50,pool60,pool62]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead43, dead47, dead50, dead60, dead62])

def pool71 : List FTab := [63,258048,266305,532610,1065220,2133960,4260880,16515072]

set_option maxHeartbeats 0 in
theorem dead71 : fits 7 pool71 = false :=
  replay_node (cs := [pool48,pool49,pool50,pool63,pool64]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead48, dead49, dead50, dead63, dead64])

def pool72 : List FTab := [4032,258048,266305,532671,1065220,2130440,4260880,16515072]

set_option maxHeartbeats 0 in
theorem dead72 : fits 7 pool72 = false :=
  replay_node (cs := [pool51,pool54,pool55,pool58,pool59,pool60,pool63]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead51, dead54, dead55, dead58, dead59, dead60, dead63])

def pool73 : List FTab := [4032,258048,266367,532610,1065220,2130440,4260880,16515072]

set_option maxHeartbeats 0 in
theorem dead73 : fits 7 pool73 = false :=
  replay_node (cs := [pool52,pool56,pool57,pool58,pool61,pool62,pool64]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead52, dead56, dead57, dead58, dead61, dead62, dead64])

def pool74 : List FTab := [63,4032,258048,266305,532610,1065220,2130440,4260880,16515072]

set_option maxHeartbeats 0 in
theorem dead74 : fits 8 pool74 = false :=
  replay_node (cs := [pool65,pool66,pool67,pool68,pool69,pool70,pool71,pool72,pool73]) (by decide) (by decide +kernel)
    (by simp [List.forall_mem_cons, dead65, dead66, dead67, dead68, dead69, dead70, dead71, dead72, dead73])

theorem certRootDead : fits 8 [63,4032,258048,266305,532610,1065220,2130440,4260880,16515072] = false :=
  dead74

theorem root_dead : fits 8 mustList = false :=
  (certRootDead : fits 8 [63,4032,258048,266305,532610,1065220,2130440,4260880,16515072] = false)

theorem obstruction : ¬ PEqualNP.Represents.RepSizeAtMost
    (fun (u : Fin 4) (v : Fin 6) => (1881599 : Nat).testBit (6*u.val + v.val)) 8 := by
  intro h
  obtain ⟨A, sub, hl⟩ := exact_to_live h
  have hr : live 8 mustList.toFinset := by
    rw [unique_root sub hl]
    exact hl
  have hit := live_runs (fun _ _ h => live_fsep h)
    (fun _ _ _ _ _ _ hn ha hd hf hnxt => fstep_complete hn ha hd hf hnxt)
    8 8 mustList hr (by decide) (by decide)
  exact Bool.noConfusion (root_dead.symm.trans hit)

end PEqualNP.Outside.L_meta_54108_not

theorem PEqualNP.Outside.L_meta_54108_not : ¬ (PEqualNP.Represents.RepSizeAtMost (fun (u : Fin 4) (v : Fin 6) => (1881599 : ℕ).testBit (6 * u.val + v.val)) 8) :=
  PEqualNP.Outside.L_meta_54108_not.obstruction
