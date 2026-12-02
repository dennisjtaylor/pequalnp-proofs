import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_pcx_527

open Finset

noncomputable section
open scoped Classical

abbrev E (n : Nat) := Fin n × Fin n

def fixed (n : Nat) : Finset (E n) :=
  univ.filter (fun u => u.1 = u.2 ∨ u.1.val = (u.2.val + 1) % n)

def data (n : Nat) : Finset (E n) := univ \ fixed n

def pm {n : Nat} (A : Finset (E n)) : Prop :=
  ∃ p : Equiv.Perm (Fin n), ∀ i, (i,p i) ∈ A

abbrev shift {n : Nat} (i : Fin n) := finRotate n i
abbrev prev {n : Nat} (i : Fin n) := (finRotate n).symm i

theorem val_shift {n} [NeZero n] (j : Fin n) :
    (shift j).val = (j.val + 1) % n := by
  change (finRotate n j).val = _
  rw [finRotate_apply]
  simp [Fin.add_def]

theorem fixed_iff {n} [NeZero n] (i j : Fin n) :
    (i,j) ∈ fixed n ↔ i = j ∨ j = prev i := by
  simp only [fixed, Finset.mem_filter, Finset.mem_univ, true_and]
  have hv := val_shift j
  have hh : i.val = (j.val+1)%n ↔ j = prev i := by
    rw [← hv]
    constructor
    · intro h
      have e : i = shift j := Fin.ext h
      rw [e]
      exact ((finRotate n).symm_apply_apply j).symm
    · intro h
      have e : shift j = i := by rw [h]; exact (finRotate n).apply_symm_apply i
      exact congrArg Fin.val e.symm
  rw [hh]

theorem translate_fixed {n} [NeZero n] (r i j : Fin n) :
    (i+r,j+r) ∈ fixed n ↔ (i,j) ∈ fixed n := by
  simp only [fixed_iff, finRotate_symm_apply]
  have hh : i+r-1 = i-1+r := by abel
  rw [hh, add_left_inj, add_left_inj]

theorem data_iff {n} [NeZero n] (i j : Fin n) :
    (i,j) ∈ data n ↔ i ≠ j ∧ j ≠ prev i := by
  simp [data, fixed_iff, not_or]

theorem shift_ne {n} [NeZero n] (hn : 3 ≤ n) (r : Fin n) : shift r ≠ r := by
  change finRotate n r ≠ r
  rw [finRotate_apply]
  intro h
  have he : (1 : Fin n) = 0 := add_left_cancel (h.trans (add_zero r).symm)
  have he' := congrArg Fin.val he
  simp [Nat.mod_eq_of_lt (show 1 < n by omega)] at he'

theorem shift_ne_prev {n} [NeZero n] (hn : 3 ≤ n) (r : Fin n) :
    shift r ≠ prev r := by
  simp only [finRotate_apply, finRotate_symm_apply]
  intro h
  have h' : (1 : Fin n) + 1 = 0 := by
    rw [← add_right_inj r]
    calc
      r + ((1 : Fin n) + 1) = (r + 1) + 1 := by abel
      _ = (r - 1) + 1 := by rw [h]
      _ = r + 0 := by simp
  have h'' := congrArg Fin.val h'
  simp [Fin.add_def, Nat.mod_eq_of_lt (show 1 < n by omega),
    Nat.mod_eq_of_lt (show 2 < n by omega)] at h''

theorem val_one {n} [NeZero n] (hn : 3 ≤ n) :
    (1 : Fin n).val = 1 := by
  simp [Nat.mod_eq_of_lt (show 1 < n by omega)]

theorem marker_perm_origin {n} [NeZero n] (hn : 3 ≤ n)
    (p : Equiv.Perm (Fin n)) (hzero : p 0 = 1)
    (hrest : ∀ i, i ≠ 0 → (i, p i) ∈ fixed n) :
    ∀ i, i ≠ 0 → i ≠ 1 → p i = i := by
  intro i
  induction h : i.val using Nat.strong_induction_on generalizing i with
  | ind k ih =>
    intro h0 h1
    rcases (fixed_iff ..).mp (hrest i h0) with hh | hh
    · exact hh.symm
    exfalso
    have kv : 2 ≤ k := by
      have zz : i.val ≠ 0 := fun e => h0 (Fin.ext (by simpa using e))
      have one : i.val ≠ 1 := fun e => h1 (Fin.ext (e.trans (val_one hn).symm))
      omega
    have hv := coe_finRotate_symm_of_ne_zero h0
    have k' : (prev i).val = k-1 := hv.trans (congrArg (·-1) h)
    have kn : prev i ≠ i := by
      intro eq
      have ev := congrArg Fin.val eq
      omega
    by_cases he : prev i = 1
    · exact h0 (p.injective (hh.trans (he.trans hzero.symm)))
    · have hne : prev i ≠ 0 := by intro eq; simp [eq] at k'; omega
      have h' := ih (k-1) (by omega) (prev i) k' hne he
      exact kn (p.injective (h'.trans hh.symm))

theorem marker_perm {n} [NeZero n] (hn : 3 ≤ n)
    (p : Equiv.Perm (Fin n)) (r : Fin n)
    (h : ∀ i, (i,p i) ∈ fixed n ∪ {(r,shift r)}) (hr : p r = shift r) :
    ∀ i, i ≠ r → i ≠ shift r → p i = i := by
  let q : Equiv.Perm (Fin n) := (finCycle r).trans (p.trans (finCycle r).symm)
  have qapp (i : Fin n) : q i = p (i+r)-r := rfl
  have hq0 : q 0 = 1 := by rw [qapp, zero_add, hr]; simp [finRotate_apply]
  have hq (i : Fin n) (hi : i ≠ 0) : (i,q i) ∈ fixed n := by
    have zone := h (i+r)
    have hd : (i+r,p (i+r)) ∉ ({(r,shift r)} : Finset _) := by
      intro he
      have hf : i+r = r := congrArg Prod.fst (mem_singleton.mp he)
      exact hi (add_right_cancel (hf.trans (zero_add r).symm))
    exact (translate_fixed r i (q i)).mp (by
      rw [qapp, sub_add_cancel]
      exact (mem_union.mp zone).resolve_right hd)
  intro i h1 h2
  have d0 : i-r ≠ 0 := fun hh => h1 (sub_eq_zero.mp hh)
  have d1 : i-r ≠ 1 := by
    intro hh
    apply h2
    have he := congrArg (·+r) hh
    simpa [finRotate_apply, add_comm] using he
  have eq := marker_perm_origin hn q hq0 hq (i-r) d0 d1
  rw [qapp, sub_add_cancel] at eq
  exact sub_left_injective eq

theorem marker_perm_back {n} [NeZero n] (hn : 3 ≤ n)
    (p : Equiv.Perm (Fin n)) (a : Fin n)
    (h : ∀ i, (i,p i) ∈ fixed n ∪ {(a, prev (prev a))}) (ha : p a = prev (prev a)) :
    ∀ i, i ≠ a → i ≠ prev a → p i = prev i := by
  let q : Equiv.Perm (Fin n) := (finRotate n).symm.trans p.symm
  have qapp (k : Fin n) : q k = p.symm (prev k) := rfl
  have sp : shift (prev a) = a := (finRotate n).apply_symm_apply a
  have hq : ∀ k, (k, q k) ∈ fixed n ∪ {(prev a, shift (prev a))} := by
    intro k
    have hpk : p (q k) = prev k := by rw [qapp]; exact p.apply_symm_apply _
    have hk := h (q k)
    rw [hpk] at hk
    rcases mem_union.mp hk with hf | hs
    · apply mem_union_left
      rcases (fixed_iff _ _).mp hf with e | e
      ·
        exact (fixed_iff _ _).mpr (Or.inr e)
      ·
        have e' : k = q k := (finRotate n).symm.injective e
        exact (fixed_iff _ _).mpr (Or.inl e')
    · apply mem_union_right
      have e := mem_singleton.mp hs
      have e1 : q k = a := congrArg Prod.fst e
      have e2 : prev k = prev (prev a) := congrArg Prod.snd e
      have e3 : k = prev a := (finRotate n).symm.injective e2
      rw [mem_singleton, e1, e3, sp]
  have hqr : q (prev a) = shift (prev a) := by
    rw [qapp, sp, ← ha]
    exact p.symm_apply_apply a
  intro i hi1 hi2
  have hne : i ≠ shift (prev a) := by rw [sp]; exact hi1
  have e := marker_perm hn q (prev a) hq hqr i hi2 hne
  rw [qapp] at e
  have e' : prev i = p i := (p.symm_apply_eq).mp e
  exact e'.symm

def queryBit {n} (Q X : Finset (E n)) : Bool :=
  decide (pm ((fixed n ∪ X) ∩ Q))

def chord {n : Nat} (x : Bool × Fin n) : E n :=
  if x.1 then (x.2, shift x.2) else (x.2, prev (prev x.2))

theorem chord_mem_data {n} [NeZero n] (hn : 4 ≤ n) (x : Bool × Fin n) :
    chord x ∈ data n := by
  obtain ⟨b, r⟩ := x
  cases b
  · simp only [chord, Bool.false_eq_true, ite_false]
    rw [data_iff]
    have sp : shift (prev r) = r := (finRotate n).apply_symm_apply r
    refine ⟨?_, ?_⟩
    · intro e
      apply shift_ne_prev (by omega) (prev r)
      rw [sp]
      exact e
    · intro e
      have e' : prev r = r := (finRotate n).symm.injective e
      apply shift_ne (by omega) (prev r)
      rw [sp]
      exact e'.symm
  · simp only [chord, ite_true]
    exact (data_iff _ _).2 ⟨(shift_ne (by omega) r).symm, shift_ne_prev (by omega) r⟩

theorem chord_injective {n} [NeZero n] (hn : 4 ≤ n) :
    Function.Injective (chord (n := n)) := by
  have three : ∀ r : Fin n, shift r ≠ prev (prev r) := by
    intro r e
    simp only [finRotate_apply, finRotate_symm_apply] at e
    have h' : (1 : Fin n) + 1 + 1 = 0 := by
      rw [← add_right_inj r]
      calc
        r + ((1 : Fin n) + 1 + 1) = (r + 1) + 1 + 1 := by abel
        _ = (r - 1 - 1) + 1 + 1 := by rw [e]
        _ = r + 0 := by abel
    have h'' := congrArg Fin.val h'
    simp [Fin.add_def, Nat.mod_eq_of_lt (show 1 < n by omega),
      Nat.mod_eq_of_lt (show 2 < n by omega), Nat.mod_eq_of_lt (show 3 < n by omega)] at h''
  rintro ⟨b, r⟩ ⟨b', r'⟩ e
  cases b <;> cases b' <;> simp only [chord, Bool.false_eq_true, ite_false, ite_true,
    Prod.mk.injEq] at e
  · rw [e.1]
  · have e2 := e.2
    rw [← e.1] at e2
    exact (three r e2.symm).elim
  · have e2 := e.2
    rw [← e.1] at e2
    exact (three r e2).elim
  · rw [e.1]

theorem query_changes_le_four {n} [NeZero n] (hn : 4 ≤ n) (Q : Finset (E n)) :
    (univ.filter (fun x : Bool × Fin n => queryBit Q {chord x} ≠ queryBit Q ∅)).card ≤ 4 := by
  by_cases base : pm ((fixed n ∪ ∅) ∩ Q)
  · have all (x : Bool × Fin n) : pm ((fixed n ∪ {chord x}) ∩ Q) := by
      rcases base with ⟨p,hp⟩
      exact ⟨p, fun i => mem_inter.mpr ⟨mem_union_left _ (by simpa using (mem_inter.mp (hp i)).1),
        (mem_inter.mp (hp i)).2⟩⟩
    have all' : ∀ x : Bool × Fin n, queryBit Q {chord x} = queryBit Q ∅ := by
      intro x
      unfold queryBit
      rw [decide_eq_true (all x), decide_eq_true base]
    simp [all']
  · have hb : ¬pm (fixed n ∩ Q) := by simpa using base
    have missing : ∃ d : Fin n, (d,d) ∉ Q := by
      by_contra! d
      exact base ⟨Equiv.refl _, fun i => mem_inter.mpr
        ⟨mem_union_left _ ((fixed_iff ..).mpr (Or.inl rfl)), d i⟩⟩
    have missing' : ∃ d : Fin n, (d, prev d) ∉ Q := by
      by_contra! d
      exact base ⟨(finRotate n).symm, fun i => mem_inter.mpr
        ⟨mem_union_left _ ((fixed_iff ..).mpr (Or.inr rfl)), d i⟩⟩
    obtain ⟨d,hd⟩ := missing
    obtain ⟨d',hd'⟩ := missing'
    refine (card_le_card (t := {(true, d), (true, prev d), (false, d'), (false, shift d')}) ?_).trans
      card_le_four
    intro x hm
    have htrue : pm ((fixed n ∪ {chord x}) ∩ Q) := by
      simpa [queryBit, hb] using (mem_filter.mp hm).2
    rcases htrue with ⟨p,hp⟩
    have hperm : ∀ i, (i,p i) ∈ fixed n ∪ {chord x} := fun i => (mem_inter.mp (hp i)).1
    have hx : p (chord x).1 = (chord x).2 := by
      by_contra hh
      apply hb
      refine ⟨p, fun i => mem_inter.mpr ⟨?_, (mem_inter.mp (hp i)).2⟩⟩
      refine (mem_union.mp (hperm i)).resolve_right ?_
      intro he
      have eq : (i,p i) = chord x := mem_singleton.mp he
      have eq' : i = (chord x).1 := congrArg Prod.fst eq
      subst eq'
      exact hh (congrArg Prod.snd eq)
    obtain ⟨b, r⟩ := x
    cases b
    · simp only [chord, Bool.false_eq_true, ite_false] at hperm hx
      have forced := marker_perm_back (by omega) p r hperm hx
      by_contra hh
      simp only [mem_insert, mem_singleton, Prod.mk.injEq, Bool.false_eq_true, false_and,
        true_and, false_or, not_or] at hh
      have h1 : d' ≠ r := fun e => hh.1 e.symm
      have h2 : d' ≠ prev r := by
        intro e
        apply hh.2
        rw [e]
        exact ((finRotate n).apply_symm_apply r).symm
      have e := forced d' h1 h2
      exact hd' (by simpa [e] using (mem_inter.mp (hp d')).2)
    · simp only [chord, ite_true] at hperm hx
      have forced := marker_perm (by omega) p r hperm hx
      by_contra hh
      simp only [mem_insert, mem_singleton, Prod.mk.injEq, Bool.true_eq_false, false_and,
        true_and, or_false, not_or] at hh
      have h1 : d ≠ r := fun e => hh.1 e.symm
      have h2 : d ≠ shift r := by
        intro e
        apply hh.2
        rw [e]
        exact ((finRotate n).symm_apply_apply r).symm
      have e := forced d h1 h2
      exact hd (by simpa [e] using (mem_inter.mp (hp d)).2)

def trace (act : Nat → List Bool → Bool) : Nat → List Bool
  | 0 => []
  | k+1 => trace act k ++ [act k (trace act k)]

def sampled {m : Nat} (act : Nat → List Bool → Bool) (i : Fin m) : Bool :=
  act i.val (trace act i.val)

theorem trace_succ (act : Nat → List Bool → Bool) (k : Nat) :
    trace act (k+1) = trace act k ++ [act k (trace act k)] := rfl

theorem trace_length (act : Nat → List Bool → Bool) (k : Nat) : (trace act k).length = k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [trace_succ, ih]

theorem trace_take {m : Nat} (act : Nat → List Bool → Bool) {k : Nat} (hk : k ≤ m) :
    (List.ofFn (sampled (m := m) act)).take k = trace act k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hlt : k < (List.ofFn (sampled (m := m) act)).length := by simpa using hk
    rw [List.take_succ_eq_append_getElem hlt, ih (by omega), trace_succ, List.getElem_ofFn]
    rfl

theorem ofFn_sampled {m : Nat} (act : Nat → List Bool → Bool) :
    List.ofFn (sampled (m := m) act) = trace act m := by
  have h := trace_take (m := m) act (le_refl m)
  rwa [List.take_of_length_le (by simp)] at h

theorem trace_succ_eq {a b : Nat → List Bool → Bool} {k : Nat} :
    trace a (k+1) = trace b (k+1) ↔
      trace a k = trace b k ∧ a k (trace a k) = b k (trace b k) := by
  rw [trace_succ, trace_succ]
  constructor
  · intro h
    have h' := List.append_inj' h rfl
    exact ⟨h'.1, by simpa using h'.2⟩
  · rintro ⟨h1, h2⟩
    rw [h2, h1]

theorem adaptive_count {ι : Type*} (U : Finset ι) (m : Nat)
    (base : Nat → List Bool → Bool) (single : ι → Nat → List Bool → Bool)
    (sep : ∀ x ∈ U, trace (single x) m ≠ trace base m)
    (inj : ∀ x ∈ U, ∀ x' ∈ U, trace (single x) m = trace (single x') m → x = x')
    (cap : ∀ k w, (U.filter (fun x => single x k w ≠ base k w)).card ≤ 4) :
    U.card ≤ 1 ∨ U.card + 5 ≤ 4 * m := by

  let C : Nat → Finset ι := fun k => U.filter (fun x => trace (single x) k = trace base k)
  have memC : ∀ k x, x ∈ C k ↔ x ∈ U ∧ trace (single x) k = trace base k :=
    fun k x => mem_filter
  have hC0 : C 0 = U := by
    ext x
    rw [memC]
    exact ⟨fun h => h.1, fun h => ⟨h, rfl⟩⟩
  have hsub : ∀ k, C (k+1) ⊆ C k := by
    intro k x hx
    rw [memC] at hx ⊢
    exact ⟨hx.1, (trace_succ_eq.mp hx.2).1⟩
  have hstep : ∀ k, (C k).card ≤ (C (k+1)).card + 4 := by
    intro k
    have hd : C k \ C (k+1) ⊆
        U.filter (fun x => single x k (trace base k) ≠ base k (trace base k)) := by
      intro x hx
      rw [mem_sdiff, memC, memC] at hx
      refine mem_filter.mpr ⟨hx.1.1, ?_⟩
      intro heq
      apply hx.2
      refine ⟨hx.1.1, trace_succ_eq.mpr ⟨hx.1.2, ?_⟩⟩
      rw [hx.1.2]
      exact heq
    have h1 := card_le_card hd
    have h2 := cap k (trace base k)
    have h3 := card_sdiff_add_card_eq_card (hsub k)
    omega
  have hchain : ∀ j, U.card ≤ (C j).card + 4 * j := by
    intro j
    induction j with
    | zero => simp [hC0]
    | succ j ih =>
      have := hstep j
      omega

  have flip : ∀ k x, trace (single x) k = trace base k →
      trace (single x) (k+1) ≠ trace base (k+1) →
      trace (single x) (k+1) = trace base k ++ [!base k (trace base k)] := by
    intro k x h1 h2
    have hne : single x k (trace base k) ≠ base k (trace base k) := by
      intro heq
      apply h2
      refine trace_succ_eq.mpr ⟨h1, ?_⟩
      rw [h1]
      exact heq
    rw [trace_succ, h1]
    congr 2
    cases hs : single x k (trace base k) <;> cases hb : base k (trace base k) <;> simp_all

  have tail1 : ∀ m', m = m' + 1 → (C m').card ≤ 1 := by
    intro m' hm
    subst hm
    apply card_le_one.mpr
    intro x hx x' hx'
    rw [memC] at hx hx'
    apply inj x hx.1 x' hx'.1
    rw [flip m' x hx.2 (sep x hx.1), flip m' x' hx'.2 (sep x' hx'.1)]

  have tail2 : ∀ m', m = m' + 2 → (C m').card ≤ (C (m'+1)).card + 2 := by
    intro m' hm
    subst hm
    let v := trace base m' ++ [!base m' (trace base m')]
    have hD : ∀ x ∈ C m' \ C (m'+1), x ∈ U ∧ trace (single x) (m'+1) = v := by
      intro x hx
      rw [mem_sdiff, memC, memC] at hx
      refine ⟨hx.1.1, flip m' x hx.1.2 ?_⟩
      intro heq
      exact hx.2 ⟨hx.1.1, heq⟩
    have hinj : Set.InjOn (fun x => single x (m'+1) v) ↑(C m' \ C (m'+1)) := by
      intro x hx x' hx' heq
      have hx2 := hD x hx
      have hx2' := hD x' hx'
      apply inj x hx2.1 x' hx2'.1
      show trace (single x) (m' + 1 + 1) = trace (single x') (m' + 1 + 1)
      rw [trace_succ (single x) (m' + 1), trace_succ (single x') (m' + 1), hx2.2, hx2'.2]
      simp only at heq
      rw [heq]
    have hcard := card_le_card_of_injOn (fun x => single x (m'+1) v)
      (t := (univ : Finset Bool)) (fun _ _ => mem_univ _) hinj
    have h3 := card_sdiff_add_card_eq_card (hsub m')
    have hb : (univ : Finset Bool).card = 2 := rfl
    omega
  have hCm : C m = ∅ := by
    ext x
    rw [memC]
    simp only [notMem_empty, iff_false, not_and]
    exact fun hx => sep x hx
  rcases m with _ | _ | m'
  · left
    rw [← hC0, hCm]
    simp
  · left
    have := tail1 0 rfl
    rwa [hC0] at this
  · right
    have h1 := hchain m'
    have h2 := tail2 m' rfl
    have h3 := tail1 (m'+1) rfl
    omega

theorem fixed_count {ι : Type*} (U : Finset ι) (m : Nat)
    (base : Fin m → Bool) (single : ι → Fin m → Bool)
    (sep : ∀ x ∈ U, single x ≠ base)
    (inj : ∀ x ∈ U, ∀ x' ∈ U, single x = single x' → x = x')
    (cap : ∀ i, (U.filter (fun x => single x i ≠ base i)).card ≤ 4) :
    2 * U.card ≤ 5 * m := by
  let σ : ι → Finset (Fin m) := fun x => univ.filter (fun i => single x i ≠ base i)
  have memσ : ∀ x i, i ∈ σ x ↔ single x i ≠ base i := by
    intro x i
    simp [σ]
  have hne : ∀ x ∈ U, (σ x).Nonempty := by
    intro x hx
    by_contra h
    rw [not_nonempty_iff_eq_empty] at h
    apply sep x hx
    funext i
    by_contra hi
    have hm : i ∈ σ x := (memσ x i).mpr hi
    rw [h] at hm
    exact notMem_empty _ hm
  have hinj : Set.InjOn σ ↑U := by
    intro x hx x' hx' heq
    apply inj x hx x' hx'
    funext i
    have h : i ∈ σ x ↔ i ∈ σ x' := by rw [heq]
    rw [memσ, memσ] at h
    cases h1 : single x i <;> cases h2 : single x' i <;> cases h3 : base i <;> simp_all
  have hsum : ∑ x ∈ U, (σ x).card ≤ 4 * m := by
    have e : ∑ x ∈ U, (σ x).card =
        ∑ i : Fin m, (U.filter (fun x => single x i ≠ base i)).card := by
      simp only [σ, card_filter]
      exact sum_comm
    rw [e]
    calc ∑ i : Fin m, (U.filter (fun x => single x i ≠ base i)).card
        ≤ ∑ _i : Fin m, 4 := sum_le_sum (fun i _ => cap i)
      _ = 4 * m := by simp [mul_comm]
  let U1 := U.filter (fun x => (σ x).card = 1)
  have hU1sub : U1 ⊆ U := filter_subset _ _
  have hU1 : U1.card ≤ m := by
    have h := card_le_card_of_injOn σ (t := powersetCard 1 (univ : Finset (Fin m)))
      (by
        intro x hx
        have hx' : x ∈ U ∧ (σ x).card = 1 :=
          mem_filter.mp (show x ∈ U.filter (fun x => (σ x).card = 1) from hx)
        exact mem_coe.mpr (mem_powersetCard.mpr ⟨subset_univ _, hx'.2⟩))
      (hinj.mono (coe_subset.mpr hU1sub))
    simpa using h
  have hpt : ∀ x ∈ U, 2 ≤ (σ x).card + (if (σ x).card = 1 then 1 else 0) := by
    intro x hx
    have := (hne x hx).card_pos
    split_ifs with h <;> omega
  have hsum2 : ∑ _x ∈ U, (2 : Nat) ≤
      ∑ x ∈ U, ((σ x).card + (if (σ x).card = 1 then 1 else 0)) := sum_le_sum hpt
  have hc : ∑ x ∈ U, (if (σ x).card = 1 then 1 else 0) = U1.card :=
    (card_filter (fun x => (σ x).card = 1) U).symm
  rw [sum_add_distrib, hc] at hsum2
  have h2 : ∑ _x ∈ U, (2 : Nat) = 2 * U.card := by simp [mul_comm]
  rw [h2] at hsum2
  omega

def exactF (n : Nat) : Finset (E n) :=
  letI : ∀ a : Prop, Decidable a := Classical.propDecidable
  (Finset.univ : Finset (E n)).filter (fun u =>
    u.1 = u.2 ∨ u.1.val = (u.2.val+1) % n)

def exactS (n : Nat) : Finset (E n) :=
  letI : ∀ a : Prop, Decidable a := Classical.propDecidable
  Finset.univ \ exactF n

def exactBit {n : Nat} (X Q : Finset (E n)) : Bool :=
  letI : ∀ a : Prop, Decidable a := Classical.propDecidable
  let pm := fun A : Finset (E n) => ∃ p : Equiv.Perm (Fin n), ∀ i, (i,p i) ∈ A
  decide (pm ((exactF n ∪ X) ∩ Q))

def exactIdentify (n m : Nat) (adapt : Bool) : Prop :=
  letI : ∀ a : Prop, Decidable a := Classical.propDecidable
  ∃ (ask : Nat → List Bool → Finset (E n)) (decode : List Bool → Finset (E n)),
    ∀ X ⊆ exactS n, X.card ≤ 1 → ∀ y : Fin m → Bool,
      let w := List.ofFn y
      (∀ i : Fin m, y i = exactBit X (ask i.val (if adapt then w.take i.val else []))) →
      decode w = X

theorem exactF_eq (n : Nat) : exactF n = fixed n := by
  ext u
  simp [exactF, fixed]

theorem exactS_eq (n : Nat) : exactS n = data n := by
  ext u
  simp [exactS, data, exactF_eq]

theorem exactBit_eq {n : Nat} (X Q : Finset (E n)) : exactBit X Q = queryBit Q X := by
  apply Bool.eq_iff_iff.mpr
  simp only [exactBit, queryBit, decide_eq_true_eq, exactF_eq]
  unfold pm
  apply exists_congr
  intro p
  simp only [mem_inter, mem_union]

theorem lower_main (n : Nat) (hn : 4 ≤ n) :
    (∀ m : Nat, exactIdentify n m true → n/2+2 ≤ m) ∧
    (∀ m : Nat, exactIdentify n m false → 4*n ≤ 5*m) := by
  have : NeZero n := ⟨by omega⟩
  have hsub : ∀ x : Bool × Fin n, ({chord x} : Finset (E n)) ⊆ exactS n := by
    intro x
    rw [exactS_eq, singleton_subset_iff]
    exact chord_mem_data hn x
  have hcard : ∀ x : Bool × Fin n, ({chord x} : Finset (E n)).card ≤ 1 := by
    intro x
    simp
  have hU : (univ : Finset (Bool × Fin n)).card = 2 * n := by
    simp
  constructor
  · intro m hm
    unfold exactIdentify at hm
    obtain ⟨ask, decode, h⟩ := hm
    have dec : ∀ X ⊆ exactS n, X.card ≤ 1 →
        decode (trace (fun k w => exactBit X (ask k w)) m) = X := by
      intro X hX hc
      have := h X hX hc (sampled (m := m) (fun k w => exactBit X (ask k w))) (by
        intro i
        rw [ite_eq_left rfl, trace_take _ i.isLt.le]
        rfl)
      rwa [ofFn_sampled] at this
    have key := adaptive_count (univ : Finset (Bool × Fin n)) m
      (fun k w => exactBit ∅ (ask k w)) (fun x k w => exactBit {chord x} (ask k w))
      (by
        intro x _ heq
        have h1 := dec {chord x} (hsub x) (hcard x)
        have h2 := dec ∅ (empty_subset _) (by simp)
        exact singleton_ne_empty (chord x) (h1.symm.trans ((congrArg decode heq).trans h2)))
      (by
        intro x _ x' _ heq
        have h1 := dec {chord x} (hsub x) (hcard x)
        have h2 := dec {chord x'} (hsub x') (hcard x')
        exact chord_injective hn
          (singleton_inj.mp (h1.symm.trans ((congrArg decode heq).trans h2))))
      (by
        intro k w
        have := query_changes_le_four hn (ask k w)
        simpa only [exactBit_eq] using this)
    rw [hU] at key
    omega
  · intro m hm
    unfold exactIdentify at hm
    obtain ⟨ask, decode, h⟩ := hm
    have dec : ∀ X ⊆ exactS n, X.card ≤ 1 →
        decode (List.ofFn (fun i : Fin m => exactBit X (ask i.val []))) = X := by
      intro X hX hc
      exact h X hX hc _ (by
        intro i
        rw [ite_eq_right Bool.false_ne_true])
    have key := fixed_count (univ : Finset (Bool × Fin n)) m
      (fun i => exactBit ∅ (ask i.val [])) (fun x i => exactBit {chord x} (ask i.val []))
      (by
        intro x _ heq
        have h1 := dec {chord x} (hsub x) (hcard x)
        have h2 := dec ∅ (empty_subset _) (by simp)
        exact singleton_ne_empty (chord x)
          (h1.symm.trans ((congrArg (fun f => decode (List.ofFn f)) heq).trans h2)))
      (by
        intro x _ x' _ heq
        have h1 := dec {chord x} (hsub x) (hcard x)
        have h2 := dec {chord x'} (hsub x') (hcard x')
        exact chord_injective hn (singleton_inj.mp
          (h1.symm.trans ((congrArg (fun f => decode (List.ofFn f)) heq).trans h2))))
      (by
        intro i
        have := query_changes_le_four hn (ask i.val [])
        simpa only [exactBit_eq] using this)
    rw [hU] at key
    omega

def cleanIdentify (n m : Nat) (adapt : Bool) : Prop :=
  ∃ (ask : Nat → List Bool → Finset (E n)) (decode : List Bool → Finset (E n)),
    ∀ X ⊆ data n, X.card ≤ 1 → ∀ y : Fin m → Bool,
      (∀ i : Fin m,
        y i = queryBit (ask i.val (if adapt then (List.ofFn y).take i.val else [])) X) →
      decode (List.ofFn y) = X

theorem exactIdentify_of_clean {n m : Nat} {adapt : Bool} (h : cleanIdentify n m adapt) :
    exactIdentify n m adapt := by
  obtain ⟨ask, decode, h⟩ := h
  refine ⟨ask, decode, fun X hX hc y => ?_⟩
  intro w hy
  refine h X (by rwa [exactS_eq] at hX) hc y (fun i => ?_)
  rw [hy i, exactBit_eq]
  split_ifs <;> rfl

def ncd (n u v : Nat) : Nat := if v ≤ u then u - v else u + n - v

def cd {n : Nat} (u v : Fin n) : Nat := ncd n u.val v.val

def rect {n : Nat} (s k : Fin n) : Finset (E n) :=
  (data n).filter (fun x => cd k x.1 ≤ cd x.2 x.1 ∧ (cd s x.1 = 0 ∨ cd x.2 x.1 < cd s x.1))

def mask {n : Nat} (s k : Fin n) (T : Finset (E n)) : Finset (E n) :=
  (((fixed n).erase (k, k)).erase (s, prev s)) ∪ T

def cell (n : Nat) [NeZero n] (a b : Nat) : E n :=
  (⟨a % n, Nat.mod_lt _ (NeZero.pos n)⟩, ⟨b % n, Nat.mod_lt _ (NeZero.pos n)⟩)

def cutPair (n : Nat) [NeZero n] (k c : Nat) : Fin n × Fin n :=
  (⟨(k + c) % n, Nat.mod_lt _ (NeZero.pos n)⟩, ⟨k % n, Nat.mod_lt _ (NeZero.pos n)⟩)

def kapA (n j : Nat) : Nat :=
  if j = 0 then n - 1 else if j = 1 then 0 else if j = 2 then 1 else if j = 3 then 3
  else if j = 4 then 4 else if j = 5 then 6 else 2 * j - 4

def offA (n j : Nat) : Nat := if 2 ≤ j ∧ j ≤ 5 then n / 2 + 1 else n / 2

def cutR (n : Nat) [NeZero n] (j : Nat) : Fin n × Fin n := cutPair n (kapA n j) (offA n j)

def excA (n : Nat) [NeZero n] (j : Nat) : Finset (E n) :=
  if j = 1 then {cell n (n / 2 + 1) (n / 2 - 1)}
  else if j = 3 then {cell n 2 3, cell n (n / 2 + 4) (n / 2 + 2)}
  else if j = 5 then {cell n 5 6, cell n 6 7, cell n 5 7, cell n (n / 2 + 7) (n / 2 + 5)}
  else {cell n (2 * j - 5) (2 * j - 4), cell n (2 * j - 4) (2 * j - 3),
    cell n (2 * j - 5) (2 * j - 3), cell n (2 * j - 4 + n / 2) (2 * j - 6 + n / 2),
    cell n (2 * j - 3 + n / 2) (2 * j - 5 + n / 2),
    cell n (2 * j - 3 + n / 2) (2 * j - 6 + n / 2)}

def nE (n : Nat) : Nat := (n / 2 + 1) / 2 + 1

def rhoA (n i : Nat) : Nat :=
  if i < nE n then 2 * i
  else if i + 2 ≤ n / 2 then 2 * (i - nE n) + 7
  else if i + 1 = n / 2 then 5
  else if i = n / 2 then 3
  else 1

def allowedA (n : Nat) [NeZero n] (i : Nat) : Finset (E n) :=
  if i < nE n then rect (cutR n (rhoA n i)).1 (cutR n (rhoA n i)).2
  else if i ≤ n / 2 + 1 then excA n (rhoA n i)
  else ∅

def coveredA (n : Nat) [NeZero n] (x : E n) : Prop :=
  (∃ j, j % 2 = 0 ∧ j ≤ n / 2 + 1 ∧ x ∈ rect (cutR n j).1 (cutR n j).2) ∨
  (∃ j, j % 2 = 1 ∧ j ≤ n / 2 + 1 ∧ x ∈ excA n j)

def cutF (n : Nat) [NeZero n] (i : Nat) : Fin n × Fin n := cutPair n i (n - n / 2)

def sigF (n : Nat) (x : E n) : Finset Nat :=
  if 2 * cd x.2 x.1 < n then (range n).filter (fun j => ncd n j x.1.val ≤ cd x.2 x.1)
  else insert ((x.2.val + 1 + n - (n - n / 2)) % n)
    (if cd x.2 x.1 + 3 ≤ n then {(x.1.val + n - (n - n / 2)) % n} else ∅)

theorem mem_data_iff_cd {n : Nat} [NeZero n] (x : E n) :
    x ∈ data n ↔ 1 ≤ cd x.2 x.1 ∧ cd x.2 x.1 + 2 ≤ n := by
  obtain ⟨a, b⟩ := x
  have ha := a.isLt
  have hb := b.isLt
  simp only [data, fixed, mem_sdiff, mem_univ, mem_filter, true_and, not_or, cd, ncd,
    Fin.ext_iff]
  by_cases hbn : b.val + 1 < n
  · rw [Nat.mod_eq_of_lt hbn]
    split_ifs <;> constructor <;> intro h <;> omega
  · have hb1 : b.val + 1 = n := by omega
    rw [hb1, Nat.mod_self]
    split_ifs <;> constructor <;> intro h <;> omega

theorem sq_le_two_pow (u : Nat) (hu : 16 ≤ u) : 16 * (u * u) ≤ 2 ^ u := by
  induction u, hu using Nat.le_induction with
  | base => norm_num
  | succ u hu ih =>
    rw [pow_succ]
    nlinarith

theorem data_card_le_pow {n : Nat} (hn : 128 ≤ n) :
    (data n).card ≤ 2 ^ ((n / 2 + 1) - (n / 2 + 1) / 2) := by
  have h1 : (data n).card ≤ n * n := by
    calc (data n).card ≤ (univ : Finset (E n)).card := card_le_card sdiff_subset
      _ = n * n := by simp
  have h2 : n ≤ 4 * ((n / 2 + 1) - (n / 2 + 1) / 2) := by omega
  have h3 : 16 ≤ (n / 2 + 1) - (n / 2 + 1) / 2 := by omega
  calc (data n).card ≤ n * n := h1
    _ ≤ (4 * ((n / 2 + 1) - (n / 2 + 1) / 2)) * (4 * ((n / 2 + 1) - (n / 2 + 1) / 2)) :=
        Nat.mul_le_mul h2 h2
    _ = 16 * (((n / 2 + 1) - (n / 2 + 1) / 2) * ((n / 2 + 1) - (n / 2 + 1) / 2)) := by ring
    _ ≤ 2 ^ ((n / 2 + 1) - (n / 2 + 1) / 2) := sq_le_two_pow _ h3

theorem sigF_nonempty {n : Nat} [NeZero n] (x : E n) : (sigF n x).Nonempty := by
  unfold sigF
  split_ifs
  · exact ⟨x.1.val, mem_filter.mpr ⟨mem_range.mpr x.1.isLt, by simp [ncd]⟩⟩
  all_goals exact insert_nonempty _ _

theorem sigF_range {n : Nat} [NeZero n] (x : E n) : sigF n x ⊆ range n := by
  intro j hj
  unfold sigF at hj
  split_ifs at hj
  · exact (mem_filter.mp hj).1
  · rcases mem_insert.mp hj with h | h
    · rw [h]
      exact mem_range.mpr (Nat.mod_lt _ (NeZero.pos n))
    · rw [mem_singleton.mp h]
      exact mem_range.mpr (Nat.mod_lt _ (NeZero.pos n))
  · rcases mem_insert.mp hj with h | h
    · rw [h]
      exact mem_range.mpr (Nat.mod_lt _ (NeZero.pos n))
    · exact absurd h (notMem_empty _)

namespace Part1

theorem val_prev_cases {n : Nat} [NeZero n] (j : Fin n) :
    (prev j).val + 1 = j.val ∨ ((prev j).val + 1 = n ∧ j.val = 0) := by
  have h := val_shift (prev j)
  have e : shift (prev j) = j := (finRotate n).apply_symm_apply j
  rw [e] at h
  have hp := (prev j).isLt
  by_cases hlt : (prev j).val + 1 < n
  · rw [Nat.mod_eq_of_lt hlt] at h
    left
    omega
  · rw [show (prev j).val + 1 = n by omega, Nat.mod_self] at h
    right
    omega

theorem prev_ne {n : Nat} [NeZero n] (hn : 3 ≤ n) (r : Fin n) : prev r ≠ r := by
  intro h
  apply shift_ne hn r
  have e : shift (prev r) = r := (finRotate n).apply_symm_apply r
  rw [h] at e
  exact e

theorem cd_eq_zero {n : Nat} [NeZero n] (r a : Fin n) : cd r a = 0 ↔ r = a := by
  have ha := a.isLt
  rw [Fin.ext_iff]
  unfold cd ncd
  split_ifs <;> constructor <;> intro h <;> omega

theorem cd_inj {n : Nat} [NeZero n] {r r' a : Fin n} (h : cd r a = cd r' a) : r = r' := by
  have hr := r.isLt
  have hr' := r'.isLt
  have ha := a.isLt
  apply Fin.ext
  unfold cd ncd at h
  split_ifs at h <;> omega

theorem cd_prev {n : Nat} [NeZero n] {r a : Fin n} (h : r ≠ a) :
    cd (prev r) a + 1 = cd r a := by
  have hv := val_prev_cases r
  have ha := a.isLt
  have hne : r.val ≠ a.val := fun e => h (Fin.ext e)
  unfold cd ncd
  split_ifs <;> omega

theorem cd_shift_right {n : Nat} [NeZero n] {k i : Fin n} (h : k ≠ i) :
    cd k (shift i) + 1 = cd k i := by
  have hv := val_shift i
  have hk := k.isLt
  have hi := i.isLt
  have hne : k.val ≠ i.val := fun e => h (Fin.ext e)
  unfold cd ncd
  rw [hv]
  by_cases hlt : i.val + 1 < n
  · rw [Nat.mod_eq_of_lt hlt]
    split_ifs <;> omega
  · rw [show i.val + 1 = n by omega, Nat.mod_self]
    split_ifs <;> omega

theorem cycle_back {n : Nat} [NeZero n] (hn : 3 ≤ n) (k : Fin n) (p : Equiv.Perm (Fin n))
    (h : ∀ i, (i, p i) ∈ fixed n) (hk : p k ≠ k) (r : Fin n) : p r = prev r := by
  have hall : ∀ j : Nat, ∀ t : Fin n, cd k t = j → p t = prev t := by
    intro j
    induction j with
    | zero =>
      intro t ht
      have hkt : k = t := (cd_eq_zero k t).mp ht
      rw [← hkt]
      rcases (fixed_iff _ _).mp (h k) with e | e
      · exact absurd e.symm hk
      · exact e
    | succ j ih =>
      intro t ht
      have hkt : k ≠ t := by
        intro e
        have := (cd_eq_zero k t).mpr e
        omega
      have hs : cd k (shift t) = j := by
        have := cd_shift_right hkt
        omega
      have e1 := ih (shift t) hs
      have e2 : prev (shift t) = t := (finRotate n).symm_apply_apply t
      rw [e2] at e1
      rcases (fixed_iff _ _).mp (h t) with e | e
      · exact absurd (p.injective (e1.trans e)) (shift_ne hn t)
      · exact e
  exact hall _ r rfl

def thruMap {n : Nat} (a b r : Fin n) : Fin n :=
  if r = a then b else if cd r a ≤ cd b a then prev r else r

theorem thruMap_cd {n : Nat} [NeZero n] (a b r : Fin n) :
    cd (thruMap a b r) a =
      if cd r a = 0 then cd b a else if cd r a ≤ cd b a then cd r a - 1 else cd r a := by
  unfold thruMap
  by_cases h0 : r = a
  · rw [ite_eq_left h0, ite_eq_left ((cd_eq_zero r a).mpr h0)]
  · have h0' : cd r a ≠ 0 := fun e => h0 ((cd_eq_zero r a).mp e)
    rw [ite_eq_right h0, ite_eq_right h0']
    by_cases h1 : cd r a ≤ cd b a
    · rw [ite_eq_left h1, ite_eq_left h1]
      have := cd_prev h0
      omega
    · rw [ite_eq_right h1, ite_eq_right h1]

theorem thruMap_injective {n : Nat} [NeZero n] (a b : Fin n) :
    Function.Injective (thruMap a b) := by
  intro r1 r2 h
  apply cd_inj (a := a)
  have e1 := thruMap_cd a b r1
  have e2 := thruMap_cd a b r2
  rw [h] at e1
  split_ifs at e1 e2 <;> omega

theorem exists_thruMap_perm {n : Nat} [NeZero n] (a b : Fin n) :
    ∃ p : Equiv.Perm (Fin n), ∀ r, p r = thruMap a b r :=
  ⟨Equiv.ofBijective _ (Finite.injective_iff_bijective.mp (thruMap_injective a b)),
    fun _ => rfl⟩

end Part1

theorem mem_rect_cutPair {n : Nat} [NeZero n] (k c : Nat) (hk : k < n) (hc : 1 ≤ c)
    (hcn : c < n) (x : E n) :
    x ∈ rect (cutPair n k c).1 (cutPair n k c).2 ↔
      x ∈ data n ∧ cd x.2 x.1 + 1 ≤ ncd n k x.1.val + c ∧ ncd n k x.1.val ≤ cd x.2 x.1 ∧
        ncd n k x.1.val + c ≤ n := by
  by_cases hx : x ∈ data n
  · have hd := (mem_data_iff_cd x).mp hx
    have ha := x.1.isLt
    have hb := x.2.isLt
    rw [rect, mem_filter]
    simp only [hx, true_and, cutPair, cd] at hd ⊢
    rw [Nat.mod_eq_of_lt hk]
    by_cases hkc : k + c < n
    · rw [Nat.mod_eq_of_lt hkc]
      unfold ncd at hd ⊢
      split_ifs at hd ⊢ <;> constructor <;> intro h <;> omega
    · rw [Nat.mod_eq_sub_mod (show n ≤ k + c by omega),
        Nat.mod_eq_of_lt (show k + c - n < n by omega)]
      unfold ncd at hd ⊢
      split_ifs at hd ⊢ <;> constructor <;> intro h <;> omega
  · constructor
    · intro h
      exact absurd (mem_filter.mp h).1 hx
    · intro h
      exact absurd h.1 hx

theorem mask_answer {n : Nat} [NeZero n] (hn : 4 ≤ n) (s k : Fin n) (T X : Finset (E n))
    (hT : T ⊆ rect s k) (hX : X ⊆ data n) :
    pm ((fixed n ∪ X) ∩ mask s k T) ↔ (X ∩ T).Nonempty := by
  have hTd : ∀ y ∈ T, y ∈ data n := fun y hy => (mem_filter.mp (hT hy)).1
  have hdF : ∀ y ∈ data n, y ∉ fixed n := fun y hy => (mem_sdiff.mp hy).2
  constructor
  · rintro ⟨p, hp⟩
    by_contra hne

    have hcell : ∀ i, (i, p i) ∈ fixed n ∧ (i, p i) ≠ (k, k) ∧ (i, p i) ≠ (s, prev s) := by
      intro i
      have h1 := mem_inter.mp (hp i)
      have hF : (i, p i) ∈ fixed n := by
        rcases mem_union.mp h1.1 with h5 | h5
        · exact h5
        · exfalso
          rcases mem_union.mp h1.2 with h2 | h2
          · exact hdF _ (hX h5) (mem_erase.mp (mem_erase.mp h2).2).2
          · exact hne ⟨_, mem_inter.mpr ⟨h5, h2⟩⟩
      rcases mem_union.mp h1.2 with h2 | h2
      · have h3 := mem_erase.mp h2
        have h4 := mem_erase.mp h3.2
        exact ⟨hF, h4.1, h3.1⟩
      · exact absurd hF (hdF _ (hTd _ h2))
    have hk : p k ≠ k := fun e => (hcell k).2.1 (by rw [e])
    have hs := Part1.cycle_back (by omega) k p (fun i => (hcell i).1) hk s
    exact (hcell s).2.2 (by rw [hs])
  · rintro ⟨⟨a, b⟩, hx⟩
    have hxX : (a, b) ∈ X := (mem_inter.mp hx).1
    have hxT : (a, b) ∈ T := (mem_inter.mp hx).2
    have hR : (a, b) ∈ data n ∧ (cd k a ≤ cd b a ∧ (cd s a = 0 ∨ cd b a < cd s a)) :=
      mem_filter.mp (hT hxT)
    obtain ⟨p, hp⟩ := Part1.exists_thruMap_perm a b
    refine ⟨p, fun i => ?_⟩
    rw [hp i]
    by_cases hia : i = a
    · have e : Part1.thruMap a b i = b := by
        unfold Part1.thruMap
        rw [ite_eq_left hia]
      rw [e, hia]
      exact mem_inter.mpr ⟨mem_union_right _ hxX, mem_union_right _ hxT⟩
    · have hia' : cd i a ≠ 0 := fun e => hia ((Part1.cd_eq_zero i a).mp e)
      by_cases hd : cd i a ≤ cd b a
      ·
        have e : Part1.thruMap a b i = prev i := by
          unfold Part1.thruMap
          rw [ite_eq_right hia, ite_eq_left hd]
        rw [e]
        have hf : (i, prev i) ∈ fixed n := (fixed_iff _ _).mpr (Or.inr rfl)
        refine mem_inter.mpr ⟨mem_union_left _ hf, mem_union_left _ ?_⟩
        refine mem_erase.mpr ⟨?_, mem_erase.mpr ⟨?_, hf⟩⟩
        · intro e
          have eis : i = s := congrArg Prod.fst e
          have h0 := hR.2.2
          rw [← eis] at h0
          rcases h0 with h0 | h0 <;> omega
        · intro e
          have e1 : i = k := congrArg Prod.fst e
          have e2 : prev i = k := congrArg Prod.snd e
          exact Part1.prev_ne (by omega) i (e2.trans e1.symm)
      ·
        have e : Part1.thruMap a b i = i := by
          unfold Part1.thruMap
          rw [ite_eq_right hia, ite_eq_right hd]
        rw [e]
        have hf : (i, i) ∈ fixed n := (fixed_iff _ _).mpr (Or.inl rfl)
        refine mem_inter.mpr ⟨mem_union_left _ hf, mem_union_left _ ?_⟩
        refine mem_erase.mpr ⟨?_, mem_erase.mpr ⟨?_, hf⟩⟩
        · intro e
          have e1 : i = s := congrArg Prod.fst e
          have e2 : i = prev s := congrArg Prod.snd e
          exact Part1.prev_ne (by omega) s (e2.symm.trans e1)
        · intro e
          have e1 : i = k := congrArg Prod.fst e
          rw [e1] at hd
          exact hd hR.2.1

def bktFirst (w : List Bool) : Option Nat :=
  if h : ∃ j, w.getD j false = true then some (Nat.find h) else none

theorem bktFirst_none {w : List Bool} (h : ∀ j, w.getD j false = false) :
    bktFirst w = none := by
  have hne : ¬ ∃ j, w.getD j false = true := by
    rintro ⟨j, hj⟩
    rw [h j] at hj
    exact Bool.false_ne_true hj
  unfold bktFirst
  rw [dite_eq_right hne]

theorem bktFirst_some {w : List Bool} {j0 : Nat} (h0 : w.getD j0 false = true)
    (hlt : ∀ j, j < j0 → w.getD j false = false) : bktFirst w = some j0 := by
  have hex : ∃ j, w.getD j false = true := ⟨j0, h0⟩
  unfold bktFirst
  rw [dite_eq_left hex, Option.some_inj, Nat.find_eq_iff]
  refine ⟨h0, fun j hj => ?_⟩
  rw [hlt j hj]
  exact Bool.false_ne_true

def bktAsk {n : Nat} (cut : Nat → Fin n × Fin n) (B : Nat → Finset (E n))
    (code : Nat → E n → Nat) (i : Nat) (w : List Bool) : Finset (E n) :=
  match bktFirst w with
  | none => mask (cut i).1 (cut i).2 (B i)
  | some i0 => mask (cut i0).1 (cut i0).2
      ((B i0).filter (fun x => (code i0 x).testBit (i - i0 - 1) = true))

def bktDecode {n : Nat} (m : Nat) (B : Nat → Finset (E n)) (code : Nat → E n → Nat)
    (w : List Bool) : Finset (E n) :=
  match bktFirst w with
  | none => ∅
  | some i0 => (B i0).filter (fun x => ∀ l, l < m - 1 - i0 →
      (code i0 x).testBit l = w.getD (i0 + 1 + l) false)

theorem bktAsk_none {n : Nat} {cut : Nat → Fin n × Fin n} {B : Nat → Finset (E n)}
    {code : Nat → E n → Nat} {i : Nat} {w : List Bool} (h : bktFirst w = none) :
    bktAsk cut B code i w = mask (cut i).1 (cut i).2 (B i) := by
  simp only [bktAsk, h]

theorem bktAsk_some {n : Nat} {cut : Nat → Fin n × Fin n} {B : Nat → Finset (E n)}
    {code : Nat → E n → Nat} {i i0 : Nat} {w : List Bool} (h : bktFirst w = some i0) :
    bktAsk cut B code i w = mask (cut i0).1 (cut i0).2
      ((B i0).filter (fun x => (code i0 x).testBit (i - i0 - 1) = true)) := by
  simp only [bktAsk, h]

theorem bktDecode_none {n m : Nat} {B : Nat → Finset (E n)} {code : Nat → E n → Nat}
    {w : List Bool} (h : bktFirst w = none) : bktDecode m B code w = ∅ := by
  simp only [bktDecode, h]

theorem bktDecode_some {n m : Nat} {B : Nat → Finset (E n)} {code : Nat → E n → Nat}
    {w : List Bool} {i0 : Nat} (h : bktFirst w = some i0) :
    bktDecode m B code w = (B i0).filter (fun x => ∀ l, l < m - 1 - i0 →
      (code i0 x).testBit l = w.getD (i0 + 1 + l) false) := by
  simp only [bktDecode, h]

theorem bkt_code_exists {α : Type*} (s : Finset α) :
    ∃ f : α → Nat, (∀ x ∈ s, f x < s.card) ∧ (∀ x ∈ s, ∀ x' ∈ s, f x = f x' → x = x') := by
  refine ⟨fun x => if hx : x ∈ s then (s.equivFin ⟨x, hx⟩).val else 0, ?_, ?_⟩
  · intro x hx
    simp only [hx, dite_true]
    exact (s.equivFin ⟨x, hx⟩).isLt
  · intro x hx x' hx' h
    simp only [hx, hx', dite_true] at h
    have := s.equivFin.injective (Fin.ext h)
    exact congrArg Subtype.val this

theorem bkt_all_false (w : List Bool) (K : Nat)
    (hstep : ∀ i, i < K → (∀ j, j < i → w.getD j false = false) → w.getD i false = false) :
    ∀ j, j < K → w.getD j false = false := by
  have key : ∀ i, i ≤ K → ∀ j, j < i → w.getD j false = false := by
    intro i
    induction i with
    | zero => intro _ j hj; exact absurd hj (Nat.not_lt_zero j)
    | succ i ih =>
      intro hi j hj
      by_cases hji : j < i
      · exact ih (by omega) j hji
      · have hje : j = i := by omega
        rw [hje]
        exact hstep i (by omega) (ih (by omega))
  intro j hj
  exact key K le_rfl j hj

theorem bkt_protocol {n : Nat} [NeZero n] (hn : 4 ≤ n) (m : Nat)
    (cut : Nat → Fin n × Fin n) (B : Nat → Finset (E n)) (code : Nat → E n → Nat)
    (hB : ∀ i, i < m → B i ⊆ rect (cut i).1 (cut i).2)
    (hcode : ∀ i, i < m → ∀ x ∈ B i, code i x < 2 ^ (m - 1 - i))
    (hinj : ∀ i, i < m → ∀ x ∈ B i, ∀ x' ∈ B i, code i x = code i x' → x = x')
    (hcov : ∀ x ∈ data n, ∃ i, i < m ∧ x ∈ B i ∧ ∀ j, j < i → x ∉ B j) :
    cleanIdentify n m true := by
  refine ⟨bktAsk cut B code, bktDecode m B code, ?_⟩
  intro X hX hXc y hy
  have hans : ∀ i (hi : i < m),
      y ⟨i, hi⟩ = queryBit (bktAsk cut B code i ((List.ofFn y).take i)) X := by
    intro i hi
    have h := hy ⟨i, hi⟩
    rw [ite_eq_left rfl] at h
    exact h
  have hgetlt : ∀ j (hj : j < m), (List.ofFn y).getD j false = y ⟨j, hj⟩ := by
    intro j hj
    rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn, dite_eq_left hj, Option.getD_some]
  have hgetge : ∀ j, m ≤ j → (List.ofFn y).getD j false = false := by
    intro j hj
    exact List.getD_eq_default _ _ (by rw [List.length_ofFn]; exact hj)
  have htake : ∀ i j, ((List.ofFn y).take i).getD j false =
      if j < i then (List.ofFn y).getD j false else false := by
    intro i j
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take]
    split_ifs <;> rfl

  have hq : ∀ i, i < m → ∀ T, T ⊆ B i →
      (queryBit (mask (cut i).1 (cut i).2 T) X = true ↔ (X ∩ T).Nonempty) := by
    intro i hi T hT
    unfold queryBit
    rw [decide_eq_true_eq]
    exact mask_answer hn _ _ T X (hT.trans (hB i hi)) hX

  have hfirst : ∀ i (hi : i < m), (∀ j, j < i → (List.ofFn y).getD j false = false) →
      (y ⟨i, hi⟩ = true ↔ (X ∩ B i).Nonempty) := by
    intro i hi hpre
    have hnone : bktFirst ((List.ofFn y).take i) = none := by
      apply bktFirst_none
      intro j
      rw [htake]
      split_ifs with hj
      · exact hpre j hj
      · rfl
    rw [hans i hi, bktAsk_none hnone]
    exact hq i hi (B i) (Subset.refl _)

  have hlater : ∀ i0 l (hi : i0 + 1 + l < m),
      (∀ j, j < i0 → (List.ofFn y).getD j false = false) →
      (List.ofFn y).getD i0 false = true →
      (y ⟨i0 + 1 + l, hi⟩ = true ↔
        (X ∩ (B i0).filter (fun x => (code i0 x).testBit l = true)).Nonempty) := by
    intro i0 l hi hpre h0
    have hsome : bktFirst ((List.ofFn y).take (i0 + 1 + l)) = some i0 := by
      apply bktFirst_some
      · rw [htake, ite_eq_left (by omega)]
        exact h0
      · intro j hj
        rw [htake, ite_eq_left (by omega)]
        exact hpre j hj
    have e : i0 + 1 + l - i0 - 1 = l := by omega
    rw [hans _ hi, bktAsk_some hsome, e]
    exact hq i0 (by omega) _ (filter_subset _ _)
  rcases X.eq_empty_or_nonempty with hXe | ⟨x, hxX⟩
  ·
    subst hXe
    have hall : ∀ j, j < m → (List.ofFn y).getD j false = false := by
      apply bkt_all_false
      intro i hi hpre
      rw [hgetlt i hi]
      cases hb : y ⟨i, hi⟩
      · rfl
      · exfalso
        obtain ⟨z, hz⟩ := (hfirst i hi hpre).mp hb
        exact notMem_empty z (mem_inter.mp hz).1
    have hnone : bktFirst (List.ofFn y) = none := by
      apply bktFirst_none
      intro j
      by_cases hj : j < m
      · exact hall j hj
      · exact hgetge j (by omega)
    exact bktDecode_none hnone
  ·
    have hXx : X = {x} := eq_singleton_iff_unique_mem.mpr
      ⟨hxX, fun z hz => card_le_one.mp hXc z hz x hxX⟩
    subst hXx
    have hxd : x ∈ data n := hX (mem_singleton_self x)
    obtain ⟨i1, hi1m, hxB, hxmin⟩ := hcov x hxd
    have hbefore : ∀ j, j < i1 → (List.ofFn y).getD j false = false := by
      apply bkt_all_false
      intro i hi hpre
      have hi' : i < m := by omega
      rw [hgetlt i hi']
      cases hb : y ⟨i, hi'⟩
      · rfl
      · exfalso
        obtain ⟨z, hz⟩ := (hfirst i hi' hpre).mp hb
        obtain ⟨hzx, hzB⟩ := mem_inter.mp hz
        rw [mem_singleton.mp hzx] at hzB
        exact hxmin i hi hzB
    have hat : (List.ofFn y).getD i1 false = true := by
      rw [hgetlt i1 hi1m]
      exact (hfirst i1 hi1m hbefore).mpr ⟨x, mem_inter.mpr ⟨mem_singleton_self x, hxB⟩⟩
    have hafter : ∀ l, l < m - 1 - i1 →
        (List.ofFn y).getD (i1 + 1 + l) false = (code i1 x).testBit l := by
      intro l hl
      have hil : i1 + 1 + l < m := by omega
      rw [hgetlt (i1 + 1 + l) hil]
      apply Bool.eq_iff_iff.mpr
      rw [hlater i1 l hil hbefore hat]
      constructor
      · rintro ⟨z, hz⟩
        obtain ⟨hzx, hzF⟩ := mem_inter.mp hz
        rw [mem_singleton.mp hzx] at hzF
        exact (mem_filter.mp hzF).2
      · intro hb
        exact ⟨x, mem_inter.mpr ⟨mem_singleton_self x, mem_filter.mpr ⟨hxB, hb⟩⟩⟩
    have hsome : bktFirst (List.ofFn y) = some i1 := bktFirst_some hat hbefore
    rw [bktDecode_some hsome]
    ext z
    rw [mem_filter, mem_singleton]
    constructor
    · rintro ⟨hzB, hz⟩
      apply hinj i1 hi1m z hzB x hxB
      apply Nat.eq_of_testBit_eq
      intro l
      by_cases hl : l < m - 1 - i1
      · rw [hz l hl, hafter l hl]
      · have hp : 2 ^ (m - 1 - i1) ≤ 2 ^ l := Nat.pow_le_pow_right (by norm_num) (by omega)
        rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (hcode i1 hi1m z hzB) hp),
          Nat.testBit_lt_two_pow (lt_of_lt_of_le (hcode i1 hi1m x hxB) hp)]
    · rintro rfl
      exact ⟨hxB, fun l hl => (hafter l hl).symm⟩

def bktBucket {n : Nat} (allowed : Nat → Finset (E n)) (i : Nat) : Finset (E n) :=
  (allowed i).filter (fun x => ∀ j, j < i → x ∉ allowed j)

theorem mem_bktBucket {n : Nat} {allowed : Nat → Finset (E n)} {i : Nat} {x : E n} :
    x ∈ bktBucket allowed i ↔ x ∈ allowed i ∧ ∀ j, j < i → x ∉ allowed j := by
  unfold bktBucket
  exact mem_filter

theorem bktBucket_sub {n : Nat} (allowed : Nat → Finset (E n)) (i : Nat) :
    bktBucket allowed i ⊆ allowed i := by
  intro x hx
  exact (mem_bktBucket.mp hx).1

theorem identify_of_buckets {n : Nat} [NeZero n] (hn : 4 ≤ n) (m : Nat)
    (cut : Nat → Fin n × Fin n) (allowed : Nat → Finset (E n))
    (hsub : ∀ i, i < m → allowed i ⊆ rect (cut i).1 (cut i).2)
    (hcov : ∀ x ∈ data n, ∃ i, i < m ∧ x ∈ allowed i)
    (hcap : ∀ i, i < m → (allowed i).card ≤ 2 ^ (m - 1 - i)) :
    cleanIdentify n m true := by
  choose code hcode hinj using fun i => bkt_code_exists (bktBucket allowed i)
  refine bkt_protocol hn m cut (bktBucket allowed) code ?_ ?_ ?_ ?_
  · intro i hi
    exact (bktBucket_sub allowed i).trans (hsub i hi)
  · intro i hi x hx
    exact lt_of_lt_of_le (hcode i x hx)
      ((card_le_card (bktBucket_sub allowed i)).trans (hcap i hi))
  · intro i _ x hx x' hx' h
    exact hinj i x hx x' hx' h
  · intro x hx
    obtain ⟨i, hi, hxi⟩ := hcov x hx
    have hex : ∃ j, x ∈ allowed j := ⟨i, hxi⟩
    refine ⟨Nat.find hex, lt_of_le_of_lt (Nat.find_min' hex hxi) hi, ?_, ?_⟩
    · exact mem_bktBucket.mpr ⟨Nat.find_spec hex, fun j hj => Nat.find_min hex hj⟩
    · intro j hj hxj
      exact Nat.find_min hex hj (mem_bktBucket.mp hxj).1

namespace P3

theorem mod2 {n v : Nat} (h : v < 2 * n) : (v < n ∧ v % n = v) ∨ (n ≤ v ∧ v % n = v - n) := by
  by_cases h1 : v < n
  · exact Or.inl ⟨h1, Nat.mod_eq_of_lt h1⟩
  · refine Or.inr ⟨by omega, ?_⟩
    rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]

theorem kapA_lt {n j : Nat} (hn : 128 ≤ n) (hj : j ≤ n / 2 + 1) : kapA n j < n := by
  unfold kapA
  split_ifs <;> omega

theorem offA_bounds (n j : Nat) : n / 2 ≤ offA n j ∧ offA n j ≤ n / 2 + 1 := by
  unfold offA
  split_ifs <;> omega

theorem kapA_big {n j : Nat} (h : 6 ≤ j) : kapA n j = 2 * j - 4 := by
  unfold kapA
  split_ifs <;> omega

theorem offA_big {n j : Nat} (h : 6 ≤ j) : offA n j = n / 2 := by
  unfold offA
  split_ifs <;> omega

theorem kapA_0 (n : Nat) : kapA n 0 = n - 1 := by simp [kapA]
theorem kapA_1 (n : Nat) : kapA n 1 = 0 := by simp [kapA]
theorem kapA_2 (n : Nat) : kapA n 2 = 1 := by simp [kapA]
theorem kapA_3 (n : Nat) : kapA n 3 = 3 := by simp [kapA]
theorem kapA_4 (n : Nat) : kapA n 4 = 4 := by simp [kapA]
theorem kapA_5 (n : Nat) : kapA n 5 = 6 := by simp [kapA]
theorem offA_0 (n : Nat) : offA n 0 = n / 2 := by simp [offA]
theorem offA_1 (n : Nat) : offA n 1 = n / 2 := by simp [offA]
theorem offA_2 (n : Nat) : offA n 2 = n / 2 + 1 := by simp [offA]
theorem offA_3 (n : Nat) : offA n 3 = n / 2 + 1 := by simp [offA]
theorem offA_4 (n : Nat) : offA n 4 = n / 2 + 1 := by simp [offA]
theorem offA_5 (n : Nat) : offA n 5 = n / 2 + 1 := by simp [offA]

theorem excA_1 {n : Nat} [NeZero n] : excA n 1 = {cell n (n / 2 + 1) (n / 2 - 1)} := by
  simp [excA]

theorem excA_3 {n : Nat} [NeZero n] :
    excA n 3 = {cell n 2 3, cell n (n / 2 + 4) (n / 2 + 2)} := by
  simp [excA]

theorem excA_5 {n : Nat} [NeZero n] :
    excA n 5 = {cell n 5 6, cell n 6 7, cell n 5 7, cell n (n / 2 + 7) (n / 2 + 5)} := by
  simp [excA]

theorem excA_big {n j : Nat} [NeZero n] (h : 7 ≤ j) :
    excA n j = {cell n (2 * j - 5) (2 * j - 4), cell n (2 * j - 4) (2 * j - 3),
      cell n (2 * j - 5) (2 * j - 3), cell n (2 * j - 4 + n / 2) (2 * j - 6 + n / 2),
      cell n (2 * j - 3 + n / 2) (2 * j - 5 + n / 2),
      cell n (2 * j - 3 + n / 2) (2 * j - 6 + n / 2)} := by
  unfold excA
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]

theorem cutR_mem {n : Nat} [NeZero n] (hn : 128 ≤ n) (j : Nat) (hjt : j ≤ n / 2 + 1)
    (x : E n) :
    x ∈ rect (cutR n j).1 (cutR n j).2 ↔
      x ∈ data n ∧ cd x.2 x.1 + 1 ≤ ncd n (kapA n j) x.1.val + offA n j ∧
        ncd n (kapA n j) x.1.val ≤ cd x.2 x.1 ∧ ncd n (kapA n j) x.1.val + offA n j ≤ n := by
  have hb := offA_bounds n j
  unfold cutR
  exact mem_rect_cutPair (kapA n j) (offA n j) (kapA_lt hn hjt) (by omega) (by omega) x

theorem early_of {n : Nat} [NeZero n] (hn : 128 ≤ n) (x : E n) (hx : x ∈ data n)
    (j K C : Nat) {a d : Nat} (ha : x.1.val = a) (hd : cd x.2 x.1 = d) (hj : j % 2 = 0)
    (hjt : j ≤ n / 2 + 1) (hK : kapA n j = K) (hC : offA n j = C)
    (h : d + 1 ≤ ncd n K a + C ∧ ncd n K a ≤ d ∧ ncd n K a + C ≤ n) : coveredA n x := by
  refine Or.inl ⟨j, hj, hjt, ?_⟩
  rw [cutR_mem hn j hjt, ha, hd, hK, hC]
  exact ⟨hx, h⟩

theorem late_of {n : Nat} [NeZero n] (x : E n) (j : Nat) (hj : j % 2 = 1)
    (hjt : j ≤ n / 2 + 1) (h : x ∈ excA n j) : coveredA n x :=
  Or.inr ⟨j, hj, hjt, h⟩

theorem eq_cell {n : Nat} [NeZero n] {x : E n} {a b : Nat} (u v : Nat) (ha : x.1.val = a)
    (hb : x.2.val = b) (hu : u < 2 * n) (hv : v < 2 * n)
    (hua : (u < n ∧ a = u) ∨ (n ≤ u ∧ a = u - n))
    (hvb : (v < n ∧ b = v) ∨ (n ≤ v ∧ b = v - n)) : x = cell n u v := by
  refine Prod.ext (Fin.ext ?_) (Fin.ext ?_)
  · show x.1.val = u % n
    rw [ha]
    rcases mod2 hu with ⟨_, h⟩ | ⟨_, h⟩ <;> rw [h] <;> omega
  · show x.2.val = v % n
    rw [hb]
    rcases mod2 hv with ⟨_, h⟩ | ⟨_, h⟩ <;> rw [h] <;> omega

theorem cell_mem {n : Nat} [NeZero n] (hn : 128 ≤ n) (j u v K C : Nat) (hjt : j ≤ n / 2 + 1)
    (hK : kapA n j = K) (hC : offA n j = C) (hu : u < 2 * n) (hv : v < 2 * n)
    (h : ∀ a b, ((u < n ∧ a = u) ∨ (n ≤ u ∧ a = u - n)) →
      ((v < n ∧ b = v) ∨ (n ≤ v ∧ b = v - n)) →
      1 ≤ ncd n b a ∧ ncd n b a + 2 ≤ n ∧ ncd n b a + 1 ≤ ncd n K a + C ∧
        ncd n K a ≤ ncd n b a ∧ ncd n K a + C ≤ n) :
    cell n u v ∈ rect (cutR n j).1 (cutR n j).2 := by
  rw [cutR_mem hn j hjt, mem_data_iff_cd, hK, hC]
  have h' := h (u % n) (v % n) (mod2 hu) (mod2 hv)
  exact ⟨⟨h'.1, h'.2.1⟩, h'.2.2⟩

end P3

theorem exc_sub_rect {n : Nat} [NeZero n] (hn : 128 ≤ n) (j : Nat) (hj : j % 2 = 1)
    (hjt : j ≤ n / 2 + 1) : excA n j ⊆ rect (cutR n j).1 (cutR n j).2 := by
  intro y hy
  rcases (show j = 1 ∨ j = 3 ∨ j = 5 ∨ 7 ≤ j by omega) with h | h | h | h
  · subst h
    rw [P3.excA_1, mem_singleton] at hy
    subst hy
    exact P3.cell_mem hn 1 _ _ _ _ hjt (P3.kapA_1 n) (P3.offA_1 n) (by omega) (by omega)
      (fun a b ha hb => by unfold ncd; split_ifs <;> omega)
  · subst h
    rw [P3.excA_3, mem_insert, mem_singleton] at hy
    rcases hy with rfl | rfl <;>
    exact P3.cell_mem hn 3 _ _ _ _ hjt (P3.kapA_3 n) (P3.offA_3 n) (by omega) (by omega)
      (fun a b ha hb => by unfold ncd; split_ifs <;> omega)
  · subst h
    rw [P3.excA_5] at hy
    simp only [mem_insert, mem_singleton] at hy
    rcases hy with rfl | rfl | rfl | rfl <;>
    exact P3.cell_mem hn 5 _ _ _ _ hjt (P3.kapA_5 n) (P3.offA_5 n) (by omega) (by omega)
      (fun a b ha hb => by unfold ncd; split_ifs <;> omega)
  · rw [P3.excA_big h] at hy
    simp only [mem_insert, mem_singleton] at hy
    rcases hy with rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact P3.cell_mem hn j _ _ _ _ hjt (P3.kapA_big (by omega)) (P3.offA_big (by omega))
      (by omega) (by omega) (fun a b ha hb => by unfold ncd; split_ifs <;> omega)

theorem cover_d1 {n : Nat} [NeZero n] (hn : 128 ≤ n) (x : E n) (hx : x ∈ data n)
    (hd : cd x.2 x.1 = 1) : coveredA n x := by
  obtain ⟨a, ha⟩ : ∃ a, x.1.val = a := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, x.2.val = b := ⟨_, rfl⟩
  have ha' : a < n := ha ▸ x.1.isLt
  have hb' : b < n := hb ▸ x.2.isLt
  have hab : (a + 1 < n ∧ b = a + 1) ∨ (a + 1 = n ∧ b = 0) := by
    have e : ncd n b a = 1 := by rw [← ha, ← hb]; exact hd
    unfold ncd at e
    split_ifs at e <;> omega
  rcases (show n ≤ a + 2 ∨ a ≤ 1 ∨ a = 2 ∨ (3 ≤ a ∧ a ≤ 4) ∨ (5 ≤ a ∧ a ≤ 6) ∨ a = 7 ∨
      (8 ≤ a ∧ a + 3 ≤ n) by omega) with h | h | h | h | h | h | h
  · exact P3.early_of hn x hx 0 _ _ ha hd rfl (by omega) (P3.kapA_0 n) (P3.offA_0 n)
      (by unfold ncd; split_ifs <;> omega)
  · exact P3.early_of hn x hx 2 _ _ ha hd rfl (by omega) (P3.kapA_2 n) (P3.offA_2 n)
      (by unfold ncd; split_ifs; omega)
  · refine P3.late_of x 3 rfl (by omega) ?_
    rw [P3.excA_3, mem_insert]
    exact Or.inl (P3.eq_cell 2 3 ha hb (by omega) (by omega) (by omega) (by omega))
  · exact P3.early_of hn x hx 4 _ _ ha hd rfl (by omega) (P3.kapA_4 n) (P3.offA_4 n)
      (by unfold ncd; split_ifs <;> omega)
  · refine P3.late_of x 5 rfl (by omega) ?_
    rw [P3.excA_5]
    simp only [mem_insert, mem_singleton]
    rcases (show a = 5 ∨ a = 6 by omega) with h5 | h5
    · exact Or.inl (P3.eq_cell 5 6 ha hb (by omega) (by omega) (by omega) (by omega))
    · exact Or.inr (Or.inl (P3.eq_cell 6 7 ha hb (by omega) (by omega) (by omega) (by omega)))
  · exact P3.early_of hn x hx 6 _ _ ha hd rfl (by omega) (P3.kapA_big (by omega))
      (P3.offA_big (by omega)) (by unfold ncd; split_ifs <;> omega)
  · obtain ⟨e, he⟩ : ∃ e, e = a + a % 2 := ⟨_, rfl⟩
    rcases (show e % 4 = 0 ∨ e % 4 = 2 by omega) with h4 | h4
    · exact P3.early_of hn x hx (e / 2 + 2) e _ ha hd (by omega) (by omega)
        (by rw [P3.kapA_big (by omega)]; omega) (P3.offA_big (by omega))
        (by unfold ncd; split_ifs <;> omega)
    · refine P3.late_of x (e / 2 + 2) (by omega) (by omega) ?_
      rw [P3.excA_big (by omega)]
      simp only [mem_insert, mem_singleton]
      rcases (show a % 2 = 1 ∨ a % 2 = 0 by omega) with h2 | h2
      · exact Or.inl (P3.eq_cell _ _ ha hb (by omega) (by omega) (by omega) (by omega))
      · exact Or.inr (Or.inl (P3.eq_cell _ _ ha hb (by omega) (by omega) (by omega) (by omega)))

theorem cover_d2 {n : Nat} [NeZero n] (hn : 128 ≤ n) (x : E n) (hx : x ∈ data n)
    (hd : cd x.2 x.1 = 2) : coveredA n x := by
  obtain ⟨a, ha⟩ : ∃ a, x.1.val = a := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, x.2.val = b := ⟨_, rfl⟩
  have ha' : a < n := ha ▸ x.1.isLt
  have hb' : b < n := hb ▸ x.2.isLt
  have hab : (a + 2 < n ∧ b = a + 2) ∨ (n ≤ a + 2 ∧ b + n = a + 2) := by
    have e : ncd n b a = 2 := by rw [← ha, ← hb]; exact hd
    unfold ncd at e
    split_ifs at e <;> omega
  rcases (show n ≤ a + 3 ∨ a ≤ 1 ∨ (2 ≤ a ∧ a ≤ 4) ∨ a = 5 ∨ (6 ≤ a ∧ a ≤ 8) ∨
      (9 ≤ a ∧ a + 4 ≤ n ∧ a % 4 = 1) ∨ (9 ≤ a ∧ a + 4 ≤ n ∧ a % 4 ≠ 1) by omega)
    with h | h | h | h | h | h | h
  · exact P3.early_of hn x hx 0 _ _ ha hd rfl (by omega) (P3.kapA_0 n) (P3.offA_0 n)
      (by unfold ncd; split_ifs <;> omega)
  · exact P3.early_of hn x hx 2 _ _ ha hd rfl (by omega) (P3.kapA_2 n) (P3.offA_2 n)
      (by unfold ncd; split_ifs; omega)
  · exact P3.early_of hn x hx 4 _ _ ha hd rfl (by omega) (P3.kapA_4 n) (P3.offA_4 n)
      (by unfold ncd; split_ifs <;> omega)
  · refine P3.late_of x 5 rfl (by omega) ?_
    rw [P3.excA_5]
    simp only [mem_insert, mem_singleton]
    exact Or.inr (Or.inr (Or.inl
      (P3.eq_cell 5 7 ha hb (by omega) (by omega) (by omega) (by omega))))
  · exact P3.early_of hn x hx 6 _ _ ha hd rfl (by omega) (P3.kapA_big (by omega))
      (P3.offA_big (by omega)) (by unfold ncd; split_ifs <;> omega)
  · refine P3.late_of x ((a + 5) / 2) (by omega) (by omega) ?_
    rw [P3.excA_big (by omega)]
    simp only [mem_insert, mem_singleton]
    exact Or.inr (Or.inr (Or.inl
      (P3.eq_cell _ _ ha hb (by omega) (by omega) (by omega) (by omega))))
  · obtain ⟨q, hq⟩ : ∃ q, q = 4 * ((a + 3) / 4) := ⟨_, rfl⟩
    exact P3.early_of hn x hx (q / 2 + 2) q _ ha hd (by omega) (by omega)
      (by rw [P3.kapA_big (by omega)]; omega) (P3.offA_big (by omega))
      (by unfold ncd; split_ifs <;> omega)

theorem cover_mid {n : Nat} [NeZero n] (hn : 128 ≤ n) (x : E n) (hx : x ∈ data n)
    (hd3 : 3 ≤ cd x.2 x.1) (hd4 : cd x.2 x.1 + 4 ≤ n) : coveredA n x := by
  obtain ⟨a, ha⟩ : ∃ a, x.1.val = a := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d, cd x.2 x.1 = d := ⟨_, rfl⟩
  have ha' : a < n := ha ▸ x.1.isLt
  obtain ⟨p, hp⟩ : ∃ p, (a + (d + 1 - n / 2) < n ∧ p = a + (d + 1 - n / 2)) ∨
      (n ≤ a + (d + 1 - n / 2) ∧ p = a + (d + 1 - n / 2) - n) := by
    by_cases h : a + (d + 1 - n / 2) < n
    · exact ⟨_, Or.inl ⟨h, rfl⟩⟩
    · exact ⟨_, Or.inr ⟨by omega, rfl⟩⟩
  rcases (show p + 1 = n ∨ p ≤ 1 ∨ (2 ≤ p ∧ p ≤ 4) ∨ (5 ≤ p ∧ p ≤ 8) ∨ (9 ≤ p ∧ p + 2 ≤ n) by
      omega) with h | h | h | h | h
  · exact P3.early_of hn x hx 0 _ _ ha hd rfl (by omega) (P3.kapA_0 n) (P3.offA_0 n)
      (by unfold ncd; split_ifs <;> omega)
  · exact P3.early_of hn x hx 2 _ _ ha hd rfl (by omega) (P3.kapA_2 n) (P3.offA_2 n)
      (by unfold ncd; split_ifs <;> omega)
  · exact P3.early_of hn x hx 4 _ _ ha hd rfl (by omega) (P3.kapA_4 n) (P3.offA_4 n)
      (by unfold ncd; split_ifs <;> omega)
  · exact P3.early_of hn x hx 6 _ _ ha hd rfl (by omega) (P3.kapA_big (by omega))
      (P3.offA_big (by omega)) (by unfold ncd; split_ifs <;> omega)
  · obtain ⟨q, hq⟩ : ∃ q, q = 4 * ((p + 3) / 4) := ⟨_, rfl⟩
    by_cases hq2 : q + 2 ≤ 2 * (n / 2)
    · exact P3.early_of hn x hx (q / 2 + 2) q _ ha hd (by omega) (by omega)
        (by rw [P3.kapA_big (by omega)]; omega) (P3.offA_big (by omega))
        (by unfold ncd; split_ifs <;> omega)
    · exact P3.early_of hn x hx 0 _ _ ha hd rfl (by omega) (P3.kapA_0 n) (P3.offA_0 n)
        (by unfold ncd; split_ifs <;> omega)

theorem cover_dn3 {n : Nat} [NeZero n] (hn : 128 ≤ n) (x : E n) (hx : x ∈ data n)
    (hd : cd x.2 x.1 + 3 = n) : coveredA n x := by
  obtain ⟨a, ha⟩ : ∃ a, x.1.val = a := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, x.2.val = b := ⟨_, rfl⟩
  obtain ⟨d, hdd⟩ : ∃ d, cd x.2 x.1 = d := ⟨_, rfl⟩
  have ha' : a < n := ha ▸ x.1.isLt
  have hb' : b < n := hb ▸ x.2.isLt
  have hab : (a ≤ 2 ∧ b + 3 = a + n) ∨ (3 ≤ a ∧ b + 3 = a) := by
    have e : ncd n b a = d := by rw [← ha, ← hb]; exact hdd
    unfold ncd at e
    split_ifs at e <;> omega
  obtain ⟨c, hc⟩ : ∃ c, (a < n / 2 ∧ c = a + n - n / 2) ∨ (n / 2 ≤ a ∧ c = a - n / 2) := by
    by_cases h : a < n / 2
    · exact ⟨_, Or.inl ⟨h, rfl⟩⟩
    · exact ⟨_, Or.inr ⟨by omega, rfl⟩⟩
  rcases (show c + 1 = n ∨ c ≤ 1 ∨ (2 ≤ c ∧ c ≤ 4) ∨ (5 ≤ c ∧ c ≤ 7) ∨ (8 ≤ c ∧ c ≤ 10) ∨
      (11 ≤ c ∧ c + 2 ≤ n ∧ c % 4 = 3) ∨ (11 ≤ c ∧ c + 2 ≤ n ∧ c % 4 ≠ 3) by omega)
    with h | h | h | h | h | h | h
  · exact P3.early_of hn x hx 0 _ _ ha hdd rfl (by omega) (P3.kapA_0 n) (P3.offA_0 n)
      (by unfold ncd; split_ifs <;> omega)
  · exact P3.early_of hn x hx 0 _ _ ha hdd rfl (by omega) (P3.kapA_0 n) (P3.offA_0 n)
      (by unfold ncd; split_ifs <;> omega)
  · exact P3.early_of hn x hx 2 _ _ ha hdd rfl (by omega) (P3.kapA_2 n) (P3.offA_2 n)
      (by unfold ncd; split_ifs <;> omega)
  · exact P3.early_of hn x hx 4 _ _ ha hdd rfl (by omega) (P3.kapA_4 n) (P3.offA_4 n)
      (by unfold ncd; split_ifs <;> omega)
  · exact P3.early_of hn x hx 6 _ _ ha hdd rfl (by omega) (P3.kapA_big (by omega))
      (P3.offA_big (by omega)) (by unfold ncd; split_ifs <;> omega)
  · refine P3.late_of x ((c + 3) / 2) (by omega) (by omega) ?_
    rw [P3.excA_big (by omega)]
    simp only [mem_insert, mem_singleton]
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (P3.eq_cell _ _ ha hb (by omega) (by omega) (by omega) (by omega))))))
  · obtain ⟨q, hq⟩ : ∃ q, q = 4 * ((c + 1) / 4) := ⟨_, rfl⟩
    exact P3.early_of hn x hx (q / 2 + 2) q _ ha hdd (by omega) (by omega)
      (by rw [P3.kapA_big (by omega)]; omega) (P3.offA_big (by omega))
      (by unfold ncd; split_ifs <;> omega)

theorem cover_dn2 {n : Nat} [NeZero n] (hn : 128 ≤ n) (x : E n) (hx : x ∈ data n)
    (hd : cd x.2 x.1 + 2 = n) : coveredA n x := by
  obtain ⟨a, ha⟩ : ∃ a, x.1.val = a := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, x.2.val = b := ⟨_, rfl⟩
  obtain ⟨d, hdd⟩ : ∃ d, cd x.2 x.1 = d := ⟨_, rfl⟩
  have ha' : a < n := ha ▸ x.1.isLt
  have hb' : b < n := hb ▸ x.2.isLt
  have hab : (a ≤ 1 ∧ b + 2 = a + n) ∨ (2 ≤ a ∧ b + 2 = a) := by
    have e : ncd n b a = d := by rw [← ha, ← hb]; exact hdd
    unfold ncd at e
    split_ifs at e <;> omega
  obtain ⟨c, hc⟩ : ∃ c, (a < n / 2 ∧ c = a + n - n / 2) ∨ (n / 2 ≤ a ∧ c = a - n / 2) := by
    by_cases h : a < n / 2
    · exact ⟨_, Or.inl ⟨h, rfl⟩⟩
    · exact ⟨_, Or.inr ⟨by omega, rfl⟩⟩
  rcases (show c + 1 = n ∨ c = 0 ∨ c = 1 ∨ (2 ≤ c ∧ c ≤ 3) ∨ c = 4 ∨ (5 ≤ c ∧ c ≤ 6) ∨
      c = 7 ∨ (8 ≤ c ∧ c ≤ 9) ∨ (10 ≤ c ∧ c + 2 ≤ n) by omega)
    with h | h | h | h | h | h | h | h | h
  · exact P3.early_of hn x hx 0 _ _ ha hdd rfl (by omega) (P3.kapA_0 n) (P3.offA_0 n)
      (by unfold ncd; split_ifs <;> omega)
  · exact P3.early_of hn x hx 0 _ _ ha hdd rfl (by omega) (P3.kapA_0 n) (P3.offA_0 n)
      (by unfold ncd; split_ifs <;> omega)
  · refine P3.late_of x 1 rfl (by omega) ?_
    rw [P3.excA_1, mem_singleton]
    exact P3.eq_cell _ _ ha hb (by omega) (by omega) (by omega) (by omega)
  · exact P3.early_of hn x hx 2 _ _ ha hdd rfl (by omega) (P3.kapA_2 n) (P3.offA_2 n)
      (by unfold ncd; split_ifs <;> omega)
  · refine P3.late_of x 3 rfl (by omega) ?_
    rw [P3.excA_3, mem_insert, mem_singleton]
    exact Or.inr (P3.eq_cell _ _ ha hb (by omega) (by omega) (by omega) (by omega))
  · exact P3.early_of hn x hx 4 _ _ ha hdd rfl (by omega) (P3.kapA_4 n) (P3.offA_4 n)
      (by unfold ncd; split_ifs <;> omega)
  · refine P3.late_of x 5 rfl (by omega) ?_
    rw [P3.excA_5]
    simp only [mem_insert, mem_singleton]
    exact Or.inr (Or.inr (Or.inr
      (P3.eq_cell _ _ ha hb (by omega) (by omega) (by omega) (by omega))))
  · exact P3.early_of hn x hx 6 _ _ ha hdd rfl (by omega) (P3.kapA_big (by omega))
      (P3.offA_big (by omega)) (by unfold ncd; split_ifs <;> omega)
  · obtain ⟨e, he⟩ : ∃ e, e = c - c % 2 := ⟨_, rfl⟩
    rcases (show e % 4 = 0 ∨ e % 4 = 2 by omega) with h4 | h4
    · exact P3.early_of hn x hx (e / 2 + 2) e _ ha hdd (by omega) (by omega)
        (by rw [P3.kapA_big (by omega)]; omega) (P3.offA_big (by omega))
        (by unfold ncd; split_ifs <;> omega)
    · refine P3.late_of x (e / 2 + 2) (by omega) (by omega) ?_
      rw [P3.excA_big (by omega)]
      simp only [mem_insert, mem_singleton]
      rcases (show c % 2 = 0 ∨ c % 2 = 1 by omega) with h2 | h2
      · exact Or.inr (Or.inr (Or.inr (Or.inl
          (P3.eq_cell _ _ ha hb (by omega) (by omega) (by omega) (by omega)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          (P3.eq_cell _ _ ha hb (by omega) (by omega) (by omega) (by omega))))))

namespace Part4

def sigSet {n : Nat} (sig : E n → Finset Nat) (i : Nat) : Finset (E n) :=
  (data n).filter (fun x => i ∈ sig x)

def sigWord {n : Nat} (sig : E n → Finset Nat) (m : Nat) (x : E n) : Fin m → Bool :=
  fun i => decide (i.val ∈ sig x)

theorem mem_sigSet {n : Nat} (sig : E n → Finset Nat) (i : Nat) (x : E n) :
    x ∈ sigSet sig i ↔ x ∈ data n ∧ i ∈ sig x := mem_filter

def ModRel (n u e : Nat) : Prop := (u < n ∧ e = u) ∨ (n ≤ u ∧ e + n = u)

def GapRel (n a b d : Nat) : Prop := (a ≤ b ∧ d = b - a) ∨ (b < a ∧ d = b + n - a)

theorem mod_rel {n u : Nat} (h : u < 2 * n) : ModRel n u (u % n) := by
  unfold ModRel
  rcases Nat.lt_or_ge u n with h1 | h1
  · exact Or.inl ⟨h1, Nat.mod_eq_of_lt h1⟩
  · refine Or.inr ⟨h1, ?_⟩
    rw [Nat.mod_eq_sub_mod h1, Nat.mod_eq_of_lt (by omega)]
    omega

theorem ncd_rel (n u v : Nat) : GapRel n v u (ncd n u v) := by
  unfold GapRel ncd
  split_ifs with h
  · exact Or.inl ⟨h, rfl⟩
  · exact Or.inr ⟨by omega, rfl⟩

theorem cd_rel {n : Nat} (x : E n) : GapRel n x.1.val x.2.val (cd x.2 x.1) :=
  ncd_rel n x.2.val x.1.val

theorem ncd_self (n a : Nat) : ncd n a a = 0 := by
  simp [ncd]

theorem ncd_succ {n a : Nat} (hn : 2 ≤ n) (ha : a < n) : ncd n ((a + 1) % n) a = 1 := by
  have k := mod_rel (n := n) (u := a + 1) (by omega)
  have g := ncd_rel n ((a + 1) % n) a
  unfold ModRel at k
  unfold GapRel at g
  omega

theorem mem_sigF_fwd {n : Nat} (x : E n) (hd : 2 * cd x.2 x.1 < n) (j : Nat) :
    j ∈ sigF n x ↔ j < n ∧ ncd n j x.1.val ≤ cd x.2 x.1 := by
  unfold sigF
  rw [ite_eq_left hd, mem_filter, mem_range]

theorem mem_sigF_bwd {n : Nat} (x : E n) (hd : ¬ 2 * cd x.2 x.1 < n) (j : Nat) :
    j ∈ sigF n x ↔ j = (x.2.val + 1 + n - (n - n / 2)) % n ∨
      (cd x.2 x.1 + 3 ≤ n ∧ j = (x.1.val + n - (n - n / 2)) % n) := by
  unfold sigF
  rw [ite_eq_right hd, mem_insert]
  by_cases h3 : cd x.2 x.1 + 3 ≤ n
  · rw [ite_eq_left h3, mem_singleton]
    simp only [h3, true_and]
  · rw [ite_eq_right h3]
    simp only [notMem_empty, h3, false_and, or_false]

theorem rect_fwd_core {n c d al : Nat} (hc : c = n - n / 2) (hf : 2 * d < n) (h : al ≤ d) :
    d + 1 ≤ al + c ∧ al ≤ d ∧ al + c ≤ n := by
  omega

theorem rect_bwd_core {n c a b d i al : Nat} (hn : 4 ≤ n) (hc : c = n - n / 2)
    (ha : a < n) (hb : b < n) (c1 : GapRel n a b d) (hd1 : 1 ≤ d) (hd2 : d + 2 ≤ n)
    (hf : ¬ 2 * d < n) (g : GapRel n a i al)
    (hi : (ModRel n (b + 1 + n - c) i) ∨ (d + 3 ≤ n ∧ ModRel n (a + n - c) i)) :
    d + 1 ≤ al + c ∧ al ≤ d ∧ al + c ≤ n := by
  unfold ModRel GapRel at *
  omega

theorem ff_core {n a b d a' b' d' p1 p2 p3 p4 : Nat} (ha : a < n) (hb : b < n)
    (ha' : a' < n) (hb' : b' < n) (c1 : GapRel n a b d) (c2 : GapRel n a' b' d')
    (hf : 2 * d < n) (hf' : 2 * d' < n)
    (n1 : GapRel n a' a p1) (e1 : p1 ≤ d') (n2 : GapRel n a a' p2) (e2 : p2 ≤ d)
    (n3 : GapRel n a' b p3) (e3 : p3 ≤ d') (n4 : GapRel n a b' p4) (e4 : p4 ≤ d) :
    a = a' ∧ b = b' := by
  unfold GapRel at *
  omega

theorem fb_core {n c a s a' b' d' e1 e2 : Nat} (hn : 4 ≤ n) (hc : c = n - n / 2)
    (ha : a < n) (ha' : a' < n) (hb' : b' < n) (ks : ModRel n (a + 1) s)
    (c2 : GapRel n a' b' d') (hd1 : 1 ≤ d') (hd2 : d' + 2 ≤ n)
    (k1 : ModRel n (b' + 1 + n - c) e1) (k2 : ModRel n (a' + n - c) e2)
    (m1 : a = e1 ∨ (d' + 3 ≤ n ∧ a = e2)) (m2 : s = e1 ∨ (d' + 3 ≤ n ∧ s = e2)) : False := by
  unfold ModRel GapRel at *
  omega

theorem ends_ne {n c a b d e1 e2 : Nat} (hn : 4 ≤ n) (hc : c = n - n / 2) (ha : a < n)
    (hb : b < n) (c1 : GapRel n a b d) (hd2 : d + 2 ≤ n)
    (k1 : ModRel n (b + 1 + n - c) e1) (k2 : ModRel n (a + n - c) e2) : e1 ≠ e2 := by
  unfold ModRel GapRel at *
  omega

theorem end1_inj {n c b b' e e' : Nat} (hn : 4 ≤ n) (hc : c = n - n / 2) (hb : b < n)
    (hb' : b' < n) (k : ModRel n (b + 1 + n - c) e) (k' : ModRel n (b' + 1 + n - c) e')
    (h : e = e') : b = b' := by
  unfold ModRel at *
  omega

theorem end2_inj {n c a a' e e' : Nat} (hn : 4 ≤ n) (hc : c = n - n / 2) (ha : a < n)
    (ha' : a' < n) (k : ModRel n (a + n - c) e) (k' : ModRel n (a' + n - c) e')
    (h : e = e') : a = a' := by
  unfold ModRel at *
  omega

theorem ends_cross {n c a b d a' b' d' e1 e2 e1' e2' : Nat} (hn : 4 ≤ n)
    (hc : c = n - n / 2) (ha : a < n) (hb : b < n) (ha' : a' < n) (hb' : b' < n)
    (c1 : GapRel n a b d) (c2 : GapRel n a' b' d')
    (hd2 : d + 2 ≤ n) (hd2' : d' + 2 ≤ n) (hf : ¬ 2 * d < n) (hf' : ¬ 2 * d' < n)
    (k1 : ModRel n (b + 1 + n - c) e1) (k2 : ModRel n (a + n - c) e2)
    (k3 : ModRel n (b' + 1 + n - c) e1') (k4 : ModRel n (a' + n - c) e2')
    (h1 : e1 = e2') (h2 : e2 = e1') : False := by
  unfold ModRel GapRel at *
  omega

theorem gap_row {n a b d a' b' d' : Nat} (ha : a < n) (ha' : a' < n)
    (c1 : GapRel n a b d) (c2 : GapRel n a' b' d') (hbb : b = b') (hdd : d = d') :
    a = a' := by
  unfold GapRel at *
  omega

theorem sigF_inj_ff {n : Nat} (x x' : E n) (hf : 2 * cd x.2 x.1 < n)
    (hf' : 2 * cd x'.2 x'.1 < n) (h : sigF n x = sigF n x') :
    x.1.val = x'.1.val ∧ x.2.val = x'.2.val := by
  have hA : x.1.val ∈ sigF n x' := by
    rw [← h]
    exact (mem_sigF_fwd x hf _).mpr ⟨x.1.isLt, by rw [ncd_self]; exact Nat.zero_le _⟩
  have hA' : x'.1.val ∈ sigF n x := by
    rw [h]
    exact (mem_sigF_fwd x' hf' _).mpr ⟨x'.1.isLt, by rw [ncd_self]; exact Nat.zero_le _⟩
  have hB : x.2.val ∈ sigF n x' := by
    rw [← h]
    exact (mem_sigF_fwd x hf _).mpr ⟨x.2.isLt, le_rfl⟩
  have hB' : x'.2.val ∈ sigF n x := by
    rw [h]
    exact (mem_sigF_fwd x' hf' _).mpr ⟨x'.2.isLt, le_rfl⟩
  exact ff_core x.1.isLt x.2.isLt x'.1.isLt x'.2.isLt (cd_rel x) (cd_rel x') hf hf'
    (ncd_rel n x.1.val x'.1.val) ((mem_sigF_fwd x' hf' _).mp hA).2
    (ncd_rel n x'.1.val x.1.val) ((mem_sigF_fwd x hf _).mp hA').2
    (ncd_rel n x.2.val x'.1.val) ((mem_sigF_fwd x' hf' _).mp hB).2
    (ncd_rel n x'.2.val x.1.val) ((mem_sigF_fwd x hf _).mp hB').2

theorem sigF_fwd_bwd {n : Nat} [NeZero n] (hn : 4 ≤ n) (x x' : E n) (hx : x ∈ data n)
    (hx' : x' ∈ data n) (hf : 2 * cd x.2 x.1 < n) (hf' : ¬ 2 * cd x'.2 x'.1 < n)
    (h : sigF n x = sigF n x') : False := by
  have hd := (mem_data_iff_cd x).mp hx
  have hd' := (mem_data_iff_cd x').mp hx'
  have ha := x.1.isLt
  have ha' := x'.1.isLt
  have hb' := x'.2.isLt
  have m1 : x.1.val ∈ sigF n x' := by
    rw [← h]
    exact (mem_sigF_fwd x hf _).mpr ⟨ha, by rw [ncd_self]; exact Nat.zero_le _⟩
  have m2 : (x.1.val + 1) % n ∈ sigF n x' := by
    rw [← h]
    refine (mem_sigF_fwd x hf _).mpr ⟨Nat.mod_lt _ (NeZero.pos n), ?_⟩
    rw [ncd_succ (by omega) ha]
    exact hd.1
  exact fb_core hn rfl ha ha' hb' (mod_rel (n := n) (u := x.1.val + 1) (by omega)) (cd_rel x')
    hd'.1 hd'.2 (mod_rel (n := n) (u := x'.2.val + 1 + n - (n - n / 2)) (by omega))
    (mod_rel (n := n) (u := x'.1.val + n - (n - n / 2)) (by omega))
    ((mem_sigF_bwd x' hf' _).mp m1) ((mem_sigF_bwd x' hf' _).mp m2)

theorem sigF_inj_bb {n : Nat} [NeZero n] (hn : 4 ≤ n) (x x' : E n) (hx : x ∈ data n)
    (hx' : x' ∈ data n) (hf : ¬ 2 * cd x.2 x.1 < n) (hf' : ¬ 2 * cd x'.2 x'.1 < n)
    (h : sigF n x = sigF n x') : x.1.val = x'.1.val ∧ x.2.val = x'.2.val := by
  have hd := (mem_data_iff_cd x).mp hx
  have hd' := (mem_data_iff_cd x').mp hx'
  have ha := x.1.isLt
  have hb := x.2.isLt
  have ha' := x'.1.isLt
  have hb' := x'.2.isLt
  have c1 := cd_rel x
  have c2 := cd_rel x'
  have k1 := mod_rel (n := n) (u := x.2.val + 1 + n - (n - n / 2)) (by omega)
  have k2 := mod_rel (n := n) (u := x.1.val + n - (n - n / 2)) (by omega)
  have k3 := mod_rel (n := n) (u := x'.2.val + 1 + n - (n - n / 2)) (by omega)
  have k4 := mod_rel (n := n) (u := x'.1.val + n - (n - n / 2)) (by omega)
  have f1 := ends_ne hn rfl ha hb c1 hd.2 k1 k2
  have f2 := ends_ne hn rfl ha' hb' c2 hd'.2 k3 k4
  have m1 : (x.2.val + 1 + n - (n - n / 2)) % n ∈ sigF n x' := by
    rw [← h]
    exact (mem_sigF_bwd x hf _).mpr (Or.inl rfl)
  have m2 : (x'.2.val + 1 + n - (n - n / 2)) % n ∈ sigF n x := by
    rw [h]
    exact (mem_sigF_bwd x' hf' _).mpr (Or.inl rfl)
  rcases (mem_sigF_bwd x' hf' _).mp m1 with h1 | ⟨g', h1⟩
  ·
    have hbb := end1_inj hn rfl hb hb' k1 k3 h1
    by_cases g : cd x.2 x.1 + 3 ≤ n
    · have m3 : (x.1.val + n - (n - n / 2)) % n ∈ sigF n x' := by
        rw [← h]
        exact (mem_sigF_bwd x hf _).mpr (Or.inr ⟨g, rfl⟩)
      rcases (mem_sigF_bwd x' hf' _).mp m3 with h3 | ⟨_, h3⟩
      · exact absurd (h1.trans h3.symm) f1
      · exact ⟨end2_inj hn rfl ha ha' k2 k4 h3, hbb⟩
    · by_cases g' : cd x'.2 x'.1 + 3 ≤ n
      · have m4 : (x'.1.val + n - (n - n / 2)) % n ∈ sigF n x := by
          rw [h]
          exact (mem_sigF_bwd x' hf' _).mpr (Or.inr ⟨g', rfl⟩)
        rcases (mem_sigF_bwd x hf _).mp m4 with h4 | ⟨g4, _⟩
        · exact absurd (h1.symm.trans h4.symm) f2
        · exact absurd g4 g
      ·
        exact ⟨gap_row ha ha' c1 c2 hbb (by omega), hbb⟩
  ·
    rcases (mem_sigF_bwd x hf _).mp m2 with h2 | ⟨_, h2⟩
    · exact absurd (h2.trans h1) f2
    · exact (ends_cross hn rfl ha hb ha' hb' c1 c2 hd.2 hd'.2 hf hf' k1 k2 k3 k4 h1
        h2.symm).elim

end Part4

theorem identify_of_sigs {n : Nat} [NeZero n] (hn : 4 ≤ n) (m : Nat)
    (cut : Nat → Fin n × Fin n) (sig : E n → Finset Nat)
    (hne : ∀ x ∈ data n, (sig x).Nonempty)
    (hrange : ∀ x ∈ data n, sig x ⊆ range m)
    (hrect : ∀ x ∈ data n, ∀ i ∈ sig x, x ∈ rect (cut i).1 (cut i).2)
    (hinj : ∀ x ∈ data n, ∀ x' ∈ data n, sig x = sig x' → x = x') :
    cleanIdentify n m false := by

  have hT : ∀ i, Part4.sigSet sig i ⊆ rect (cut i).1 (cut i).2 := by
    intro i x hx
    have hx' := (Part4.mem_sigSet sig i x).mp hx
    exact hrect x hx'.1 i hx'.2
  have ans : ∀ X : Finset (E n), X ⊆ data n → ∀ i,
      queryBit (mask (cut i).1 (cut i).2 (Part4.sigSet sig i)) X =
        decide ((X ∩ Part4.sigSet sig i).Nonempty) := by
    intro X hX i
    unfold queryBit
    exact decide_eq_decide.mpr
      (mask_answer hn (cut i).1 (cut i).2 (Part4.sigSet sig i) X (hT i) hX)

  refine ⟨fun i _ => mask (cut i).1 (cut i).2 (Part4.sigSet sig i),
    fun w => if h : ∃ x, x ∈ data n ∧ w = List.ofFn (Part4.sigWord sig m x)
      then {Classical.choose h} else ∅, ?_⟩
  intro X hX hc y hy
  have hy2 : ∀ i : Fin m, y i = decide ((X ∩ Part4.sigSet sig i.val).Nonempty) := by
    intro i
    rw [← ans X hX i.val]
    exact hy i
  dsimp only
  rcases eq_empty_or_nonempty X with h0 | ⟨x, hxX⟩
  ·
    subst h0
    have hno : ¬ ∃ x, x ∈ data n ∧ List.ofFn y = List.ofFn (Part4.sigWord sig m x) := by
      rintro ⟨x, hxd, hx⟩
      obtain ⟨i, hi⟩ := hne x hxd
      have him : i < m := mem_range.mp (hrange x hxd hi)
      have e := congrFun (List.ofFn_inj.mp hx) ⟨i, him⟩
      rw [hy2 ⟨i, him⟩] at e
      simp [Part4.sigWord, hi] at e
    rw [dite_eq_right hno]
  ·
    have hX1 : X = {x} := eq_singleton_iff_unique_mem.mpr
      ⟨hxX, fun x' hx' => card_le_one.mp hc x' hx' x hxX⟩
    subst hX1
    have hxd : x ∈ data n := hX (mem_singleton_self x)
    have hw : List.ofFn y = List.ofFn (Part4.sigWord sig m x) := by
      congr 1
      funext i
      rw [hy2 i]
      unfold Part4.sigWord
      apply decide_eq_decide.mpr
      constructor
      · rintro ⟨z, hz⟩
        rw [mem_inter, mem_singleton] at hz
        rw [hz.1] at hz
        exact ((Part4.mem_sigSet sig i.val x).mp hz.2).2
      · intro hi
        exact ⟨x, mem_inter.mpr
          ⟨mem_singleton_self x, (Part4.mem_sigSet sig i.val x).mpr ⟨hxd, hi⟩⟩⟩
    have hex : ∃ x', x' ∈ data n ∧ List.ofFn y = List.ofFn (Part4.sigWord sig m x') :=
      ⟨x, hxd, hw⟩
    rw [dite_eq_left hex]
    have hc' := Classical.choose_spec hex
    congr 1
    apply hinj _ hc'.1 x hxd
    have hww : Part4.sigWord sig m (Classical.choose hex) = Part4.sigWord sig m x :=
      List.ofFn_inj.mp (hc'.2.symm.trans hw)
    ext i
    by_cases him : i < m
    · have e := congrFun hww ⟨i, him⟩
      unfold Part4.sigWord at e
      exact decide_eq_decide.mp e
    · constructor
      · intro hi
        exact absurd (mem_range.mp (hrange _ hc'.1 hi)) him
      · intro hi
        exact absurd (mem_range.mp (hrange _ hxd hi)) him

theorem sigF_rect {n : Nat} [NeZero n] (hn : 4 ≤ n) (x : E n) (hx : x ∈ data n) (i : Nat)
    (hi : i ∈ sigF n x) : x ∈ rect (cutF n i).1 (cutF n i).2 := by
  have hin : i < n := mem_range.mp (sigF_range x hi)
  refine (mem_rect_cutPair i (n - n / 2) hin (by omega) (by omega) x).mpr ⟨hx, ?_⟩
  have hdd := (mem_data_iff_cd x).mp hx
  by_cases hf : 2 * cd x.2 x.1 < n
  · exact Part4.rect_fwd_core rfl hf ((Part4.mem_sigF_fwd x hf i).mp hi).2
  · have ha := x.1.isLt
    have hb := x.2.isLt
    refine Part4.rect_bwd_core hn rfl ha hb (Part4.cd_rel x) hdd.1 hdd.2 hf
      (Part4.ncd_rel n i x.1.val) ?_
    rcases (Part4.mem_sigF_bwd x hf i).mp hi with h1 | ⟨h3, h1⟩
    · left
      rw [h1]
      exact Part4.mod_rel (by omega)
    · right
      refine ⟨h3, ?_⟩
      rw [h1]
      exact Part4.mod_rel (by omega)

theorem sigF_inj {n : Nat} [NeZero n] (hn : 4 ≤ n) (x x' : E n) (hx : x ∈ data n)
    (hx' : x' ∈ data n) (h : sigF n x = sigF n x') : x = x' := by
  suffices hv : x.1.val = x'.1.val ∧ x.2.val = x'.2.val from
    Prod.ext (Fin.ext hv.1) (Fin.ext hv.2)
  by_cases hf : 2 * cd x.2 x.1 < n <;> by_cases hf' : 2 * cd x'.2 x'.1 < n
  · exact Part4.sigF_inj_ff x x' hf hf' h
  · exact (Part4.sigF_fwd_bwd hn x x' hx hx' hf hf' h).elim
  · exact (Part4.sigF_fwd_bwd hn x' x hx' hx hf' hf h.symm).elim
  · exact Part4.sigF_inj_bb hn x x' hx hx' hf hf' h

theorem cover {n : Nat} [NeZero n] (hn : 128 ≤ n) (x : E n) (hx : x ∈ data n) :
    coveredA n x := by
  have hd := (mem_data_iff_cd x).mp hx
  rcases (show cd x.2 x.1 = 1 ∨ cd x.2 x.1 = 2 ∨ (3 ≤ cd x.2 x.1 ∧ cd x.2 x.1 + 4 ≤ n) ∨
      cd x.2 x.1 + 3 = n ∨ cd x.2 x.1 + 2 = n by omega) with h | h | h | h | h
  · exact cover_d1 hn x hx h
  · exact cover_d2 hn x hx h
  · exact cover_mid hn x hx h.1 h.2
  · exact cover_dn3 hn x hx h
  · exact cover_dn2 hn x hx h

theorem rhoA_early {n i : Nat} (h : i < nE n) : rhoA n i = 2 * i := by
  unfold rhoA
  rw [ite_eq_left h]

theorem rhoA_late {n : Nat} (hn : 128 ≤ n) (i : Nat) (h1 : nE n ≤ i) :
    rhoA n i % 2 = 1 ∧ rhoA n i ≤ n / 2 + 1 := by
  unfold rhoA nE
  unfold nE at h1
  split_ifs <;> omega

theorem rhoA_surj {n : Nat} (hn : 128 ≤ n) (j : Nat) (hj : j % 2 = 1) (hjt : j ≤ n / 2 + 1) :
    ∃ i, nE n ≤ i ∧ i ≤ n / 2 + 1 ∧ rhoA n i = j := by
  unfold rhoA nE
  by_cases h1 : j = 1
  · exact ⟨n / 2 + 1, by omega, le_refl _, by split_ifs <;> omega⟩
  by_cases h3 : j = 3
  · exact ⟨n / 2, by omega, by omega, by split_ifs <;> omega⟩
  by_cases h5 : j = 5
  · exact ⟨n / 2 - 1, by omega, by omega, by split_ifs <;> omega⟩
  · exact ⟨(n / 2 + 1) / 2 + 1 + (j - 7) / 2, by omega, by omega, by split_ifs <;> omega⟩

theorem excA_card_le {n : Nat} [NeZero n] (j : Nat) :
    (excA n j).card ≤ (if j = 1 then 1 else if j = 3 then 2 else if j = 5 then 4 else 6) := by
  unfold excA
  split_ifs
  · exact (card_singleton _).le
  · exact card_le_two
  · exact card_le_four
  · exact card_le_six

theorem excA_late_card {n : Nat} [NeZero n] (i : Nat) (h1 : nE n ≤ i)
    (h2 : i ≤ n / 2 + 1) : (excA n (rhoA n i)).card ≤ 2 ^ (n / 2 + 1 - i) := by
  refine (excA_card_le (rhoA n i)).trans ?_
  have hnE : ¬ i < nE n := by omega
  rcases (show i + 2 ≤ n / 2 ∨ i + 1 = n / 2 ∨ i = n / 2 ∨ i = n / 2 + 1 by omega)
    with h | h | h | h
  · have hr : rhoA n i = 2 * (i - nE n) + 7 := by
      unfold rhoA
      rw [ite_eq_right hnE, ite_eq_left h]
    rw [hr, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    calc 6 ≤ 2 ^ 3 := by norm_num
      _ ≤ 2 ^ (n / 2 + 1 - i) := Nat.pow_le_pow_right (by norm_num) (by omega)
  · have hr : rhoA n i = 5 := by
      unfold rhoA
      rw [ite_eq_right hnE, ite_eq_right (by omega), ite_eq_left h]
    rw [hr, show n / 2 + 1 - i = 2 by omega]
    norm_num
  · have hr : rhoA n i = 3 := by
      unfold rhoA
      rw [ite_eq_right hnE, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h]
    rw [hr, show n / 2 + 1 - i = 1 by omega]
    norm_num
  · have hr : rhoA n i = 1 := by
      unfold rhoA
      rw [ite_eq_right hnE, ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega)]
    rw [hr, show n / 2 + 1 - i = 0 by omega]
    norm_num

theorem allowedA_sub {n : Nat} [NeZero n] (hn : 128 ≤ n) (i : Nat) :
    allowedA n i ⊆ rect (cutR n (rhoA n i)).1 (cutR n (rhoA n i)).2 := by
  unfold allowedA
  split_ifs with h1 h2
  · exact Subset.refl _
  · have h := rhoA_late hn i (by omega)
    exact exc_sub_rect hn _ h.1 h.2
  · exact empty_subset _

theorem allowedA_cover {n : Nat} [NeZero n] (hn : 128 ≤ n) (x : E n) (hx : x ∈ data n) :
    ∃ i, i ≤ n / 2 + 1 ∧ x ∈ allowedA n i := by
  rcases cover hn x hx with ⟨j, hj, hjt, hxj⟩ | ⟨j, hj, hjt, hxj⟩
  · have hi : j / 2 < nE n := by unfold nE; omega
    refine ⟨j / 2, by omega, ?_⟩
    unfold allowedA
    rw [ite_eq_left hi, rhoA_early hi, show 2 * (j / 2) = j by omega]
    exact hxj
  · obtain ⟨i, hi1, hi2, hi3⟩ := rhoA_surj hn j hj hjt
    refine ⟨i, hi2, ?_⟩
    unfold allowedA
    rw [ite_eq_right (by omega), ite_eq_left hi2, hi3]
    exact hxj

theorem allowedA_card {n : Nat} [NeZero n] (hn : 128 ≤ n) (m : Nat) (hm : n / 2 + 2 ≤ m)
    (i : Nat) (hi : i < m) : (allowedA n i).card ≤ 2 ^ (m - 1 - i) := by
  unfold allowedA
  split_ifs with h1 h2
  · calc (rect (cutR n (rhoA n i)).1 (cutR n (rhoA n i)).2).card ≤ (data n).card :=
          card_le_card (filter_subset _ _)
      _ ≤ 2 ^ ((n / 2 + 1) - (n / 2 + 1) / 2) := data_card_le_pow hn
      _ ≤ 2 ^ (m - 1 - i) := Nat.pow_le_pow_right (by norm_num) (by unfold nE at h1; omega)
  · exact (excA_late_card i (by omega) h2).trans
      (Nat.pow_le_pow_right (by norm_num) (by omega))
  · simp

theorem upper_adaptive (n : Nat) (hn : 4 ≤ n) (h128 : 128 ≤ n) (m : Nat)
    (hm : n / 2 + 2 ≤ m) : exactIdentify n m true := by
  have : NeZero n := ⟨by omega⟩
  refine exactIdentify_of_clean (identify_of_buckets hn m (fun i => cutR n (rhoA n i))
    (allowedA n) (fun i _ => allowedA_sub h128 i) (fun x hx => ?_)
    (fun i hi => allowedA_card h128 m hm i hi))
  obtain ⟨i, hi, hx'⟩ := allowedA_cover h128 x hx
  exact ⟨i, by omega, hx'⟩

theorem upper_fixed (n : Nat) (hn : 4 ≤ n) : exactIdentify n n false := by
  have : NeZero n := ⟨by omega⟩
  exact exactIdentify_of_clean (identify_of_sigs hn n (cutF n) (sigF n)
    (fun x _ => sigF_nonempty x) (fun x _ => sigF_range x)
    (fun x hx i hi => sigF_rect hn x hx i hi)
    (fun x hx x' hx' h => sigF_inj hn x x' hx hx' h))

end
end PEqualNP.Outside.L_pcx_527

theorem PEqualNP.Outside.L_pcx_527 : (letI : ∀ a : Prop, Decidable a := Classical.propDecidable
∀ n : Nat, 4 ≤ n →
  let E := Fin n × Fin n
  let F := (Finset.univ : Finset E).filter (fun u =>
    u.1 = u.2 ∨ u.1.val = (u.2.val+1) % n)
  let S := Finset.univ \ F
  let pm := fun A : Finset E => ∃ p : Equiv.Perm (Fin n), ∀ i, (i,p i) ∈ A
  let identify := fun (m : Nat) (adapt : Bool) =>
    ∃ (ask : Nat → List Bool → Finset E) (decode : List Bool → Finset E),
      ∀ X ⊆ S, X.card ≤ 1 → ∀ y : Fin m → Bool,
        let w := List.ofFn y
        (∀ i : Fin m, y i = decide (pm ((F ∪ X) ∩
          ask i.val (if adapt then w.take i.val else [])))) → decode w = X
  (∀ m : Nat, identify m true → n/2+2 ≤ m) ∧
  (128 ≤ n → ∀ m : Nat, identify m true ↔ n/2+2 ≤ m) ∧
  identify n false ∧ (∀ m : Nat, identify m false → 4*n ≤ 5*m)) := by
  intro n hn E F S pm identify
  have low := PEqualNP.Outside.L_pcx_527.lower_main n hn
  exact ⟨low.1, fun h128 m => ⟨low.1 m,
    fun hm => PEqualNP.Outside.L_pcx_527.upper_adaptive n hn h128 m hm⟩,
    PEqualNP.Outside.L_pcx_527.upper_fixed n hn, low.2⟩
