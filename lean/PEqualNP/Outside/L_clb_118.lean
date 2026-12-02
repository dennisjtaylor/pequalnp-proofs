import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_118

namespace aux.C826

open Classical

def loc (n : ℕ) (hn : 0 < n) (k : ℕ) : Fin n :=
  ⟨k % n, Nat.mod_lt _ hn⟩

lemma loc_mod_right (n : ℕ) (hn : 0 < n) (a b : ℕ) :
    loc n hn (a + b % n) = loc n hn (a + b) := by
  apply Fin.ext
  change (a + b % n) % n = (a + b) % n
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]

lemma loc_mod_left (n : ℕ) (hn : 0 < n) (a b : ℕ) :
    loc n hn (a % n + b) = loc n hn (a + b) := by
  apply Fin.ext
  change (a % n + b) % n = (a + b) % n
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]

def shiftFin (n : ℕ) (hn : 0 < n) (i : Fin n) : Fin n ≃ Fin n where
  toFun x := loc n hn (i.val + x.val)
  invFun y := loc n hn (y.val + (n - i.val))
  left_inv x := by
    apply Fin.ext
    change ((i.val + x.val) % n + (n - i.val)) % n = x.val
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    have h1 : i.val + x.val + (n - i.val) = x.val + n := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt x.isLt]
  right_inv y := by
    apply Fin.ext
    change (i.val + (y.val + (n - i.val)) % n) % n = y.val
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    have h1 : i.val + (y.val + (n - i.val)) = y.val + n := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt y.isLt]

def shift (n : ℕ) (hn : 0 < n) (i : Fin n) (w : Fin n → Bool) : Fin n → Bool :=
  fun x => w (loc n hn (i.val + x.val))

def shiftEquiv (n : ℕ) (hn : 0 < n) (i : Fin n) : (Fin n → Bool) ≃ (Fin n → Bool) where
  toFun w := fun x => w (shiftFin n hn i x)
  invFun v := fun y => v ((shiftFin n hn i).symm y)
  left_inv w := by
    funext y
    simp
  right_inv v := by
    funext x
    simp

lemma shiftEquiv_apply (n : ℕ) (hn : 0 < n) (i : Fin n) (w : Fin n → Bool) :
    shiftEquiv n hn i w = shift n hn i w := rfl

lemma shift_injective (n : ℕ) (hn : 0 < n) (i : Fin n) :
    Function.Injective (shift n hn i) :=
  (shiftEquiv n hn i).injective

def hasRun (n t : ℕ) (hn : 0 < n) (w : Fin n → Bool) (s : Fin n) : Prop :=
  ∀ k : Fin t, w (loc n hn (s.val + k.val)) = false

lemma hasRun_shift (n t : ℕ) (hn : 0 < n) (i : Fin n) (w : Fin n → Bool) (s : Fin n) :
    hasRun n t hn (shift n hn i w) s ↔ hasRun n t hn w (loc n hn (i.val + s.val)) := by
  have heq : ∀ k : Fin t,
      loc n hn (i.val + (loc n hn (s.val + k.val)).val) =
      loc n hn ((loc n hn (i.val + s.val)).val + k.val) := by
    intro k
    apply Fin.ext
    change (i.val + (s.val + k.val) % n) % n = ((i.val + s.val) % n + k.val) % n
    rw [Nat.add_mod i.val, Nat.mod_mod, ← Nat.add_mod]
    rw [Nat.add_mod ((i.val + s.val) % n), Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
  constructor
  · intro h k
    have hk := h k
    dsimp only [shift] at hk
    rw [heq k] at hk
    exact hk
  · intro h k
    have hk := h k
    dsimp only [shift]
    rw [heq k]
    exact hk

noncomputable def Prescribed0 (n t : ℕ) (hn : 0 < n) (htn : t + 3 ≤ n) :
    Finset (Fin n → Bool) :=
  Finset.univ.filter (fun v =>
    v ⟨0, hn⟩ = true ∧
    v ⟨n - t - 1, by omega⟩ = true ∧
    ∀ k : Fin t, v ⟨n - t + k.val, by omega⟩ = false)

def mkWord (n t : ℕ) (htn : t + 3 ≤ n) (f : Fin (n - t - 2) → Bool) : Fin n → Bool :=
  fun x =>
    if hx : 1 ≤ x.val ∧ x.val < n - t - 1 then
      f ⟨x.val - 1, by omega⟩
    else if x.val = 0 ∨ x.val = n - t - 1 then
      true
    else
      false

lemma mkWord_injective (n t : ℕ) (htn : t + 3 ≤ n) :
    Function.Injective (mkWord n t htn) := by
  intro f g hfg
  funext j
  have h1 := congrFun hfg ⟨j.val + 1, by omega⟩
  have hcond : 1 ≤ j.val + 1 ∧ j.val + 1 < n - t - 1 := by omega
  dsimp only [mkWord] at h1
  rw [dif_pos hcond, dif_pos hcond] at h1
  have hidx : (⟨j.val + 1 - 1, by omega⟩ : Fin (n - t - 2)) = j := by
    apply Fin.ext
    simp
  rw [hidx] at h1
  exact h1

lemma prescribed0_eq_image (n t : ℕ) (hn : 0 < n) (htn : t + 3 ≤ n) :
    Prescribed0 n t hn htn = Finset.univ.image (mkWord n t htn) := by
  ext v
  simp only [Prescribed0, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
  constructor
  · rintro ⟨hv0, hvl, hvz⟩
    refine ⟨fun j => v ⟨j.val + 1, by omega⟩, ?_⟩
    funext x
    dsimp only [mkWord]
    by_cases hx : 1 ≤ x.val ∧ x.val < n - t - 1
    · rw [dif_pos hx]
      congr 1
      apply Fin.ext
      dsimp
      omega
    · rw [dif_neg hx]
      by_cases h0 : x.val = 0 ∨ x.val = n - t - 1
      · rw [if_pos h0]
        rcases h0 with h0 | hl
        · have hx0 : x = ⟨0, hn⟩ := Fin.ext h0
          rw [hx0, hv0]
        · have hxl : x = ⟨n - t - 1, by omega⟩ := Fin.ext hl
          rw [hxl, hvl]
      · rw [if_neg h0]
        have hklt : x.val - (n - t) < t := by omega
        have hkx : (⟨n - t + (x.val - (n - t)), by omega⟩ : Fin n) = x := by
          apply Fin.ext
          dsimp
          omega
        have hz := hvz ⟨x.val - (n - t), hklt⟩
        rw [hkx] at hz
        exact hz.symm
  · rintro ⟨f, rfl⟩
    refine ⟨?_, ?_, ?_⟩
    · dsimp only [mkWord]
      have h1 : ¬ (1 ≤ (0 : ℕ) ∧ (0 : ℕ) < n - t - 1) := by omega
      rw [dif_neg h1, if_pos (Or.inl rfl)]
    · dsimp only [mkWord]
      have h1 : ¬ (1 ≤ n - t - 1 ∧ n - t - 1 < n - t - 1) := by omega
      rw [dif_neg h1, if_pos (Or.inr rfl)]
    · intro k
      dsimp only [mkWord]
      have h1 : ¬ (1 ≤ n - t + k.val ∧ n - t + k.val < n - t - 1) := by omega
      have h2 : ¬ (n - t + k.val = 0 ∨ n - t + k.val = n - t - 1) := by omega
      rw [dif_neg h1, if_neg h2]

lemma card_Prescribed0 (n t : ℕ) (hn : 0 < n) (htn : t + 3 ≤ n) :
    (Prescribed0 n t hn htn).card = 2 ^ (n - t - 2) := by
  rw [prescribed0_eq_image, Finset.card_image_of_injective _ (mkWord_injective n t htn),
    Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]

noncomputable def Good0 (n t : ℕ) (hn : 0 < n) (htn : t + 3 ≤ n) :
    Finset (Fin n → Bool) :=
  (Prescribed0 n t hn htn).filter (fun v => ∀ s : Fin n, s.val ≠ n - t → ¬ hasRun n t hn v s)

lemma bad_s_range (n t : ℕ) (hn : 0 < n) (htn : t + 3 ≤ n) (ht : 0 < t)
    {v : Fin n → Bool} (hv : v ∈ Prescribed0 n t hn htn)
    {s : Fin n} (hsne : s.val ≠ n - t) (hrun : hasRun n t hn v s) :
    1 ≤ s.val ∧ s.val + t ≤ n - t - 1 := by
  simp only [Prescribed0, Finset.mem_filter, Finset.mem_univ, true_and] at hv
  rcases hv with ⟨hv0, hvl, _⟩
  constructor
  · by_contra h0
    have hs0 : s.val = 0 := by omega
    have hr := hrun ⟨0, ht⟩
    have hloc : loc n hn (s.val + 0) = ⟨0, hn⟩ := by
      apply Fin.ext
      simp [loc, hs0]
    rw [hloc, hv0] at hr
    exact Bool.noConfusion hr
  · by_contra hbig
    by_cases hle : s.val ≤ n - t - 1
    · have hklt : n - t - 1 - s.val < t := by omega
      have hr := hrun ⟨n - t - 1 - s.val, hklt⟩
      have hloc : loc n hn (s.val + (n - t - 1 - s.val)) = ⟨n - t - 1, by omega⟩ := by
        apply Fin.ext
        have hsum : s.val + (n - t - 1 - s.val) = n - t - 1 := by omega
        change (s.val + (n - t - 1 - s.val)) % n = n - t - 1
        rw [hsum, Nat.mod_eq_of_lt (by omega)]
      rw [hloc, hvl] at hr
      exact Bool.noConfusion hr
    · have hklt : n - s.val < t := by omega
      have hr := hrun ⟨n - s.val, hklt⟩
      have hloc : loc n hn (s.val + (n - s.val)) = ⟨0, hn⟩ := by
        apply Fin.ext
        have hsum : s.val + (n - s.val) = n := by omega
        change (s.val + (n - s.val)) % n = 0
        rw [hsum, Nat.mod_self]
      rw [hloc, hv0] at hr
      exact Bool.noConfusion hr

lemma card_bad_s_mul (n t : ℕ) (hn : 0 < n) (htn : t + 3 ≤ n)
    (s : Fin n) (hs1 : 1 ≤ s.val) (hs2 : s.val + t ≤ n - t - 1) :
    ((Prescribed0 n t hn htn).filter (fun v => hasRun n t hn v s)).card * 2 ^ t ≤
      2 ^ (n - t - 2) := by
  let B := (Prescribed0 n t hn htn).filter (fun v => hasRun n t hn v s)
  let φ : (Fin n → Bool) × (Fin t → Bool) → (Fin n → Bool) :=
    fun p x =>
      if hx : s.val ≤ x.val ∧ x.val < s.val + t then
        p.2 ⟨x.val - s.val, by omega⟩
      else
        p.1 x
  have hmaps : ∀ p ∈ B ×ˢ (Finset.univ : Finset (Fin t → Bool)),
      φ p ∈ Prescribed0 n t hn htn := by
    intro p hp
    simp only [Finset.mem_product, Finset.mem_univ, and_true, B, Finset.mem_filter] at hp
    rcases hp with ⟨hpP, _⟩
    simp only [Prescribed0, Finset.mem_filter, Finset.mem_univ, true_and] at hpP ⊢
    rcases hpP with ⟨hv0, hvl, hvz⟩
    refine ⟨?_, ?_, ?_⟩
    · dsimp only [φ]
      have hc : ¬ (s.val ≤ 0 ∧ 0 < s.val + t) := by omega
      rw [dif_neg hc]
      exact hv0
    · dsimp only [φ]
      have hc : ¬ (s.val ≤ n - t - 1 ∧ n - t - 1 < s.val + t) := by omega
      rw [dif_neg hc]
      exact hvl
    · intro k
      dsimp only [φ]
      have hc : ¬ (s.val ≤ n - t + k.val ∧ n - t + k.val < s.val + t) := by omega
      rw [dif_neg hc]
      exact hvz k
  have hinj : Set.InjOn φ ↑(B ×ˢ (Finset.univ : Finset (Fin t → Bool))) := by
    rintro ⟨v₁, g₁⟩ h1 ⟨v₂, g₂⟩ h2 heq
    simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_univ, and_true, B,
      Finset.mem_filter] at h1 h2
    have hg : g₁ = g₂ := by
      funext k
      have hx := congrFun heq ⟨s.val + k.val, by omega⟩
      have hc : s.val ≤ s.val + k.val ∧ s.val + k.val < s.val + t := by omega
      dsimp only [φ] at hx
      rw [dif_pos hc, dif_pos hc] at hx
      have hidx : (⟨s.val + k.val - s.val, by omega⟩ : Fin t) = k := by
        apply Fin.ext
        dsimp
        omega
      rw [hidx] at hx
      exact hx
    have hv : v₁ = v₂ := by
      funext x
      by_cases hc : s.val ≤ x.val ∧ x.val < s.val + t
      · have hklt : x.val - s.val < t := by omega
        have hloc : loc n hn (s.val + (x.val - s.val)) = x := by
          apply Fin.ext
          have hsum : s.val + (x.val - s.val) = x.val := by omega
          change (s.val + (x.val - s.val)) % n = x.val
          rw [hsum, Nat.mod_eq_of_lt x.isLt]
        have hr1 := h1.2 ⟨x.val - s.val, hklt⟩
        have hr2 := h2.2 ⟨x.val - s.val, hklt⟩
        rw [hloc] at hr1 hr2
        rw [hr1, hr2]
      · have hx := congrFun heq x
        dsimp only [φ] at hx
        rw [dif_neg hc, dif_neg hc] at hx
        exact hx
    exact Prod.ext hv hg
  have hle := Finset.card_le_card_of_injOn φ hmaps hinj
  rw [Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin, card_Prescribed0] at hle
  exact hle

lemma card_Good0 (n t : ℕ) (hn : 0 < n) (htn : t + 3 ≤ n) (h2n : 2 * n ≤ 2 ^ t) :
    2 ^ (n - t - 3) ≤ (Good0 n t hn htn).card := by
  have ht : 0 < t := by
    by_contra h0
    have ht0 : t = 0 := by omega
    rw [ht0] at h2n
    norm_num at h2n
    omega
  let Bad := Prescribed0 n t hn htn \ Good0 n t hn htn
  let S := (Finset.univ : Finset (Fin n)).filter (fun s => s.val ≠ n - t)
  have hsub : Bad ⊆ S.biUnion (fun s => (Prescribed0 n t hn htn).filter (fun v => hasRun n t hn v s)) := by
    intro v hv
    simp only [Bad, Good0, Finset.mem_sdiff, Finset.mem_filter] at hv
    rcases hv with ⟨hvP, hvnot⟩
    have hex : ∃ s : Fin n, s.val ≠ n - t ∧ hasRun n t hn v s := by
      by_contra hall
      push Not at hall
      exact hvnot ⟨hvP, hall⟩
    rcases hex with ⟨s, hsne, hrun⟩
    exact Finset.mem_biUnion.mpr ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsne⟩,
      Finset.mem_filter.mpr ⟨hvP, hrun⟩⟩
  have hbad_le : Bad.card ≤ ∑ s ∈ S, ((Prescribed0 n t hn htn).filter (fun v => hasRun n t hn v s)).card :=
    (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have hterm : ∀ s ∈ S,
      ((Prescribed0 n t hn htn).filter (fun v => hasRun n t hn v s)).card * 2 ^ t ≤ 2 ^ (n - t - 2) := by
    intro s hs
    have hsne : s.val ≠ n - t := (Finset.mem_filter.mp hs).2
    by_cases hr : 1 ≤ s.val ∧ s.val + t ≤ n - t - 1
    · exact card_bad_s_mul n t hn htn s hr.1 hr.2
    · have hemp : (Prescribed0 n t hn htn).filter (fun v => hasRun n t hn v s) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro v hv hrun
        exact hr (bad_s_range n t hn htn ht hv hsne hrun)
      rw [hemp, Finset.card_empty, zero_mul]
      exact Nat.zero_le _
  have hS_card : S.card ≤ n := by
    calc S.card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_card (Finset.filter_subset _ _)
      _ = n := by simp
  have hbad_mul : Bad.card * 2 ^ t ≤ n * 2 ^ (n - t - 2) := by
    calc Bad.card * 2 ^ t
        ≤ (∑ s ∈ S, ((Prescribed0 n t hn htn).filter (fun v => hasRun n t hn v s)).card) * 2 ^ t :=
          Nat.mul_le_mul_right _ hbad_le
      _ = ∑ s ∈ S, ((Prescribed0 n t hn htn).filter (fun v => hasRun n t hn v s)).card * 2 ^ t :=
          Finset.sum_mul _ _ _
      _ ≤ ∑ _s ∈ S, 2 ^ (n - t - 2) := Finset.sum_le_sum hterm
      _ = S.card * 2 ^ (n - t - 2) := by simp
      _ ≤ n * 2 ^ (n - t - 2) := Nat.mul_le_mul_right _ hS_card
  have h2mul : (2 * Bad.card) * 2 ^ t ≤ 2 ^ (n - t - 2) * 2 ^ t := by
    calc (2 * Bad.card) * 2 ^ t
        = 2 * (Bad.card * 2 ^ t) := by ring
      _ ≤ 2 * (n * 2 ^ (n - t - 2)) := Nat.mul_le_mul_left 2 hbad_mul
      _ = (2 * n) * 2 ^ (n - t - 2) := by ring
      _ ≤ 2 ^ t * 2 ^ (n - t - 2) := Nat.mul_le_mul_right _ h2n
      _ = 2 ^ (n - t - 2) * 2 ^ t := by ring
  have h2bad : 2 * Bad.card ≤ 2 ^ (n - t - 2) :=
    Nat.le_of_mul_le_mul_right h2mul (by positivity)
  have hpow : 2 ^ (n - t - 2) = 2 * 2 ^ (n - t - 3) := by
    have heq : n - t - 2 = (n - t - 3) + 1 := by omega
    rw [heq, pow_succ']
  have hbad_bound : Bad.card ≤ 2 ^ (n - t - 3) := by omega
  have hsum : Bad.card + (Good0 n t hn htn).card = (Prescribed0 n t hn htn).card :=
    Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
  rw [card_Prescribed0] at hsum
  omega

lemma good0_hasRun_iff (n t : ℕ) (hn : 0 < n) (htn : t + 3 ≤ n)
    {v : Fin n → Bool} (hv : v ∈ Good0 n t hn htn) (s : Fin n) :
    hasRun n t hn v s ↔ s.val = n - t := by
  simp only [Good0, Prescribed0, Finset.mem_filter, Finset.mem_univ, true_and] at hv
  rcases hv with ⟨⟨_, _, hvz⟩, huniq⟩
  constructor
  · intro hrun
    by_contra hne
    exact huniq s hne hrun
  · intro hs k
    have hloc : loc n hn (s.val + k.val) = ⟨n - t + k.val, by omega⟩ := by
      apply Fin.ext
      change (s.val + k.val) % n = n - t + k.val
      rw [hs, Nat.mod_eq_of_lt (by omega)]
    rw [hloc]
    exact hvz k

noncomputable def Good (n t : ℕ) (hn : 0 < n) (htn : t + 3 ≤ n) (i : Fin n) :
    Finset (Fin n → Bool) :=
  (Good0 n t hn htn).image (shiftEquiv n hn i).symm

lemma mem_Good_iff (n t : ℕ) (hn : 0 < n) (htn : t + 3 ≤ n)
    (i : Fin n) (w : Fin n → Bool) :
    w ∈ Good n t hn htn i ↔ shift n hn i w ∈ Good0 n t hn htn := by
  simp only [Good, Finset.mem_image]
  constructor
  · rintro ⟨v, hv, rfl⟩
    rw [← shiftEquiv_apply, Equiv.apply_symm_apply]
    exact hv
  · intro h
    exact ⟨shift n hn i w, h, by rw [← shiftEquiv_apply, Equiv.symm_apply_apply]⟩

lemma card_Good (n t : ℕ) (hn : 0 < n) (htn : t + 3 ≤ n) (i : Fin n) :
    (Good n t hn htn i).card = (Good0 n t hn htn).card :=
  Finset.card_image_of_injective _ (shiftEquiv n hn i).symm.injective

lemma good_unique_site (n t : ℕ) (hn : 0 < n) (htn : t + 3 ≤ n) (ht : 0 < t)
    {i j : Fin n} {w : Fin n → Bool}
    (hi : w ∈ Good n t hn htn i) (hj : w ∈ Good n t hn htn j) :
    i = j := by
  rw [mem_Good_iff] at hi hj
  have hri : hasRun n t hn w (loc n hn (i.val + (n - t))) :=
    (hasRun_shift n t hn i w ⟨n - t, by omega⟩).mp
      ((good0_hasRun_iff n t hn htn hi ⟨n - t, by omega⟩).mpr rfl)
  have hrj_shift : hasRun n t hn (shift n hn j w) (loc n hn (i.val + (n - t) + (n - j.val))) := by
    rw [hasRun_shift]
    have hloc : loc n hn (j.val + (loc n hn (i.val + (n - t) + (n - j.val))).val) =
        loc n hn (i.val + (n - t)) := by
      apply Fin.ext
      change (j.val + (i.val + (n - t) + (n - j.val)) % n) % n = (i.val + (n - t)) % n
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      have hsum : j.val + (i.val + (n - t) + (n - j.val)) = i.val + (n - t) + n := by omega
      rw [hsum, Nat.add_mod_right]
    rw [hloc]
    exact hri
  have heq := (good0_hasRun_iff n t hn htn hj _).mp hrj_shift
  change (i.val + (n - t) + (n - j.val)) % n = n - t at heq
  have hmod : (i.val + (n - j.val)) % n = 0 := by
    have hstep : ((i.val + (n - t) + (n - j.val)) + t) % n = (n - t + t) % n := by
      calc ((i.val + (n - t) + (n - j.val)) + t) % n
          = ((i.val + (n - t) + (n - j.val)) % n + t % n) % n := Nat.add_mod _ _ _
        _ = ((n - t) % n + t % n) % n := by rw [heq, Nat.mod_eq_of_lt (show n - t < n by omega)]
        _ = (n - t + t) % n := (Nat.add_mod _ _ _).symm
    have hl : i.val + (n - t) + (n - j.val) + t = i.val + (n - j.val) + n := by omega
    have hr : n - t + t = n := by omega
    rw [hl, hr, Nat.add_mod_right, Nat.mod_self] at hstep
    exact hstep
  have hij : i.val = j.val := by
    by_cases hle : j.val ≤ i.val
    · have h1 : i.val + (n - j.val) = (i.val - j.val) + n := by omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hmod
      omega
    · have hlt : i.val + (n - j.val) < n := by omega
      rw [Nat.mod_eq_of_lt hlt] at hmod
      omega
  exact Fin.ext hij

def win (n w : ℕ) (hn : 0 < n) (x : Fin n → Bool) (i : Fin n) : Fin (w + 1) → Bool :=
  fun j => x (loc n hn (i.val + j.val))

def solSet (n w : ℕ) (hn : 0 < n) (tab : (Fin n × (Fin (w + 1) → Bool)) → Bool) :
    Finset (Fin n → Bool) :=
  (Finset.univ : Finset (Fin n → Bool)).filter
    (fun x => ∀ i : Fin n, tab (i, win n w hn x i) = true)

theorem case_small_n (n w : ℕ) (hn : 0 < n) (hw : 0 < w) (hle : n ≤ w + 1) :
    let D := 2 ^ w
    let J := 2 ^ (min n (w + 1))
    let K := min (2 ^ n) (n * D)
    let Word := Fin n → Bool
    let Slot := Fin n × (Fin (w + 1) → Bool)
    ∃ (M : ℕ) (base : Slot → Bool) (port : Fin M → Slot)
        (code : Fin M → Word) (fixed : Finset Word),
      J ≤ M ∧ K ≤ 64 * M ∧ (n - w) * D ≤ 2 * M ∧ Function.Injective port ∧
      Function.Injective code ∧ (∀ i, base (port i) = false ∧ code i ∉ fixed) ∧
      (fixed.card = 0 ∨ fixed.card = D) ∧ (n ≤ w + 1 → M = 2 ^ n ∧ fixed = ∅) ∧
      ∀ enabled : Finset (Fin M), solSet n w hn (fun slot =>
        base slot || decide (slot ∈ enabled.image port)) = fixed ∪ enabled.image code := by
  intro D J K Word Slot
  let M := 2 ^ n
  let eW : Fin M ≃ Word := (Fintype.equivFinOfCardEq (by simp [M, Word])).symm
  let code : Fin M → Word := fun k => eW k
  let port : Fin M → Slot := fun k => (⟨0, hn⟩, win n w hn (code k) ⟨0, hn⟩)
  let base : Slot → Bool := fun slot => decide (slot.1.val ≠ 0)
  have hwin0_inj : ∀ x y : Word, win n w hn x ⟨0, hn⟩ = win n w hn y ⟨0, hn⟩ → x = y := by
    intro x y hxy
    funext j
    have hj : j.val < w + 1 := by omega
    have h := congrFun hxy ⟨j.val, hj⟩
    dsimp only [win, loc] at h
    have hmod : (0 + j.val) % n = j.val := by rw [Nat.zero_add, Nat.mod_eq_of_lt j.isLt]
    have hfin : (⟨(0 + j.val) % n, Nat.mod_lt _ hn⟩ : Fin n) = j := Fin.ext hmod
    rw [hfin] at h
    exact h
  have hcode_inj : Function.Injective code := eW.injective
  have hport_inj : Function.Injective port := by
    intro a b hab
    have h2 := (Prod.ext_iff.mp hab).2
    exact hcode_inj (hwin0_inj _ _ h2)
  refine ⟨M, base, port, code, ∅, ?_, ?_, ?_, hport_inj, hcode_inj, ?_, ?_, ?_, ?_⟩
  · dsimp only [J, M]; rw [Nat.min_eq_left hle]
  · have hK : K ≤ 2 ^ n := Nat.min_le_left _ _
    dsimp only [M]; omega
  · by_cases hnw : n ≤ w
    · have : n - w = 0 := by omega
      rw [this, zero_mul]; exact Nat.zero_le _
    · have hnw1 : n = w + 1 := by omega
      have hsub : n - w = 1 := by omega
      rw [hsub, one_mul]
      dsimp only [D, M]
      rw [hnw1, pow_succ']
      omega
  · intro k
    exact ⟨by simp [base, port], Finset.notMem_empty _⟩
  · left; rfl
  · intro _; exact ⟨rfl, rfl⟩
  · intro enabled
    ext x
    simp only [solSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.empty_union,
      Finset.mem_image, Bool.or_eq_true, decide_eq_true_eq]
    constructor
    · intro hall
      have h0 := hall ⟨0, hn⟩
      simp only [base, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, false_or] at h0
      obtain ⟨k, hk, hpk⟩ := h0
      have h2 : win n w hn (code k) ⟨0, hn⟩ = win n w hn x ⟨0, hn⟩ := (Prod.ext_iff.mp hpk).2
      exact ⟨k, hk, hwin0_inj _ _ h2⟩
    · rintro ⟨k, hk, rfl⟩ i
      by_cases hi : i.val = 0
      · right
        have hi0 : i = ⟨0, hn⟩ := Fin.ext hi
        rw [hi0]
        exact ⟨k, hk, rfl⟩
      · left
        simp [base, hi]

theorem case_mid_small (n w : ℕ) (hn : 0 < n) (hw : 0 < w) (hlo : w + 2 ≤ n) (hhi : n ≤ w + 3) :
    let D := 2 ^ w
    let J := 2 ^ (min n (w + 1))
    let K := min (2 ^ n) (n * D)
    let Word := Fin n → Bool
    let Slot := Fin n × (Fin (w + 1) → Bool)
    ∃ (M : ℕ) (base : Slot → Bool) (port : Fin M → Slot)
        (code : Fin M → Word) (fixed : Finset Word),
      J ≤ M ∧ K ≤ 64 * M ∧ (n - w) * D ≤ 2 * M ∧ Function.Injective port ∧
      Function.Injective code ∧ (∀ i, base (port i) = false ∧ code i ∉ fixed) ∧
      (fixed.card = 0 ∨ fixed.card = D) ∧ (n ≤ w + 1 → M = 2 ^ n ∧ fixed = ∅) ∧
      ∀ enabled : Finset (Fin M), solSet n w hn (fun slot =>
        base slot || decide (slot ∈ enabled.image port)) = fixed ∪ enabled.image code := by
  intro D J K Word Slot
  let M := 2 ^ (w + 1)
  let ePat : Fin M ≃ (Fin (w + 1) → Bool) := (Fintype.equivFinOfCardEq (by simp [M])).symm
  let port : Fin M → Slot := fun k => (⟨0, hn⟩, ePat k)
  let code : Fin M → Word := fun k j => if hj : j.val < w + 1 then ePat k ⟨j.val, hj⟩ else false
  let base : Slot → Bool := fun slot =>
    if slot.1.val = 0 then false
    else if slot.1.val + w < n then !(slot.2 ⟨w, by omega⟩)
    else true
  have hport_inj : Function.Injective port := by
    intro a b hab
    exact ePat.injective (Prod.ext_iff.mp hab).2
  have hcode_inj : Function.Injective code := by
    intro a b hab
    apply ePat.injective
    funext j
    have h := congrFun hab ⟨j.val, by omega⟩
    dsimp only [code] at h
    rw [dif_pos j.isLt, dif_pos j.isLt] at h
    exact h
  refine ⟨M, base, port, code, ∅, ?_, ?_, ?_, hport_inj, hcode_inj, ?_, ?_, ?_, ?_⟩
  · dsimp only [J, M]; rw [Nat.min_eq_right (by omega)]
  · have hK : K ≤ 2 ^ n := Nat.min_le_left _ _
    have hpow : 2 ^ n ≤ 2 ^ (w + 3) := Nat.pow_le_pow_right (by omega) hhi
    have h4 : 2 ^ (w + 3) = 4 * 2 ^ (w + 1) := by
      have : w + 3 = (w + 1) + 2 := by omega
      rw [this, pow_add]; ring
    dsimp only [M]; omega
  · have h1 : (n - w) * D ≤ 3 * 2 ^ w := Nat.mul_le_mul_right _ (by omega)
    have h2 : 2 * M = 4 * 2 ^ w := by dsimp only [M]; rw [pow_succ']; ring
    omega
  · intro k
    exact ⟨by simp [base, port], Finset.notMem_empty _⟩
  · left; rfl
  · intro hle; omega
  · intro enabled
    ext x
    simp only [solSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.empty_union,
      Finset.mem_image, Bool.or_eq_true, decide_eq_true_eq]
    constructor
    · intro hall
      have h0 := hall ⟨0, hn⟩
      simp only [base, ↓reduceIte, Bool.false_eq_true, false_or] at h0
      obtain ⟨k, hk, hpk⟩ := h0
      have hpat : ePat k = win n w hn x ⟨0, hn⟩ := (Prod.ext_iff.mp hpk).2
      refine ⟨k, hk, ?_⟩
      funext j
      dsimp only [code]
      by_cases hj : j.val < w + 1
      · rw [dif_pos hj]
        have hv := congrFun hpat ⟨j.val, hj⟩
        dsimp only [win, loc] at hv
        have hfin : (⟨(0 + j.val) % n, Nat.mod_lt _ hn⟩ : Fin n) = j :=
          Fin.ext (by dsimp; rw [Nat.zero_add, Nat.mod_eq_of_lt j.isLt])
        rw [hfin] at hv
        exact hv
      · rw [dif_neg hj]
        have hi_lt : j.val - w < n := by omega
        have hi_ne0 : j.val - w ≠ 0 := by omega
        have hi_add : (j.val - w) + w < n := by omega
        have hi := hall ⟨j.val - w, hi_lt⟩
        rcases hi with hbase | ⟨k', _, hpk'⟩
        · dsimp only [base] at hbase
          rw [if_neg hi_ne0, if_pos hi_add] at hbase
          dsimp only [win, loc] at hbase
          have hfin : (⟨((j.val - w) + w) % n, Nat.mod_lt _ hn⟩ : Fin n) = j :=
            Fin.ext (by
              dsimp
              have hs : j.val - w + w = j.val := by omega
              rw [hs, Nat.mod_eq_of_lt j.isLt])
          rw [hfin] at hbase
          cases hxj : x j <;> simp [hxj] at hbase ⊢
        · have h1 := congrArg Fin.val (Prod.ext_iff.mp hpk').1
          dsimp only [port] at h1
          omega
    · rintro ⟨k, hk, rfl⟩ i
      by_cases hi0 : i.val = 0
      · right
        have hi : i = ⟨0, hn⟩ := Fin.ext hi0
        rw [hi]
        refine ⟨k, hk, Prod.ext rfl ?_⟩
        funext j
        dsimp only [port, win, loc, code]
        have hlt : (0 + j.val) % n = j.val := by rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
        simp only [hlt, j.isLt, ↓reduceDIte]
      · left
        dsimp only [base]
        rw [if_neg hi0]
        by_cases hiw : i.val + w < n
        · rw [if_pos hiw]
          dsimp only [win, loc, code]
          have hnot : ¬ (i.val + w) % n < w + 1 := by rw [Nat.mod_eq_of_lt hiw]; omega
          simp [hnot]
        · rw [if_neg hiw]

def parBool (k : ℕ) : Bool := k % 2 == 1

theorem parBool_add (a b : ℕ) : parBool (a + b) = xor (parBool a) (parBool b) := by
  unfold parBool
  have ha : a % 2 = 0 ∨ a % 2 = 1 := by omega
  have hb : b % 2 = 0 ∨ b % 2 = 1 := by omega
  rcases ha with ha | ha <;> rcases hb with hb | hb <;> simp [Nat.add_mod, ha, hb]

def statePar {w : ℕ} (s : Fin w → Bool) : Bool :=
  parBool (∑ r : Fin w, (s r).toNat)

def mkEven {w : ℕ} (hw : 0 < w) (f : Fin (w - 1) → Bool) : Fin w → Bool :=
  fun r => if hr : r.val = 0 then parBool (∑ j : Fin (w - 1), (f j).toNat) else f ⟨r.val - 1, by omega⟩

theorem mkEven_inj {w : ℕ} (hw : 0 < w) : Function.Injective (mkEven hw) := by
  intro f g hfg
  funext j
  have h := congrFun hfg ⟨j.val + 1, by omega⟩
  dsimp only [mkEven] at h
  have hne : j.val + 1 ≠ 0 := by omega
  rw [dif_neg hne, dif_neg hne] at h
  have hidx : (⟨j.val + 1 - 1, by omega⟩ : Fin (w - 1)) = j := Fin.ext (by simp)
  rw [hidx] at h
  exact h

theorem statePar_mkEven {w : ℕ} (hw : 0 < w) (f : Fin (w - 1) → Bool) :
    statePar (mkEven hw f) = false := by
  unfold statePar
  let i0 : Fin w := ⟨0, hw⟩
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i0)]
  have hrest : (∑ r ∈ Finset.univ.erase i0, (mkEven hw f r).toNat) =
      ∑ j : Fin (w - 1), (f j).toNat := by
    refine Finset.sum_bij (fun r hr => ⟨r.val - 1, by
      have hne : r ≠ i0 := (Finset.mem_erase.mp hr).1
      have hv : r.val ≠ 0 := fun h => hne (Fin.ext h)
      omega⟩) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro a ha b hb hab
      have ha0 : a.val ≠ 0 := fun h => (Finset.mem_erase.mp ha).1 (Fin.ext h)
      have hb0 : b.val ≠ 0 := fun h => (Finset.mem_erase.mp hb).1 (Fin.ext h)
      have hv := congrArg Fin.val hab; dsimp only at hv
      exact Fin.ext (by omega)
    · intro j _
      refine ⟨⟨j.val + 1, by omega⟩, Finset.mem_erase.mpr ⟨by simp [i0, Fin.ext_iff], Finset.mem_univ _⟩,
        Fin.ext (by simp)⟩
    · intro r hr
      have hv : r.val ≠ 0 := fun h => (Finset.mem_erase.mp hr).1 (Fin.ext h)
      dsimp only [mkEven]
      rw [dif_neg hv]
  rw [hrest, parBool_add]
  have h0 : mkEven hw f i0 = parBool (∑ j : Fin (w - 1), (f j).toNat) := by
    dsimp only [mkEven, i0]; rw [dif_pos rfl]
  rw [h0]
  have hp : ∀ b : Bool, parBool b.toNat = b := fun b => by cases b <;> rfl
  rw [hp]
  cases parBool (∑ j : Fin (w - 1), (f j).toNat) <;> rfl

theorem mkEven_surj_even {w : ℕ} (hw : 0 < w) (s : Fin w → Bool) (hs : statePar s = false) :
    ∃ f : Fin (w - 1) → Bool, mkEven hw f = s := by
  let f : Fin (w - 1) → Bool := fun j => s ⟨j.val + 1, by omega⟩
  refine ⟨f, ?_⟩
  funext r
  by_cases hr : r.val = 0
  · have hr0 : r = ⟨0, hw⟩ := Fin.ext hr
    rw [hr0]
    dsimp only [mkEven]
    rw [dif_pos rfl]
    let i0 : Fin w := ⟨0, hw⟩
    have hsum : (∑ x : Fin w, (s x).toNat) = (s i0).toNat + ∑ j : Fin (w - 1), (f j).toNat := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i0)]
      congr 1
      refine Finset.sum_bij (fun x hx => ⟨x.val - 1, by
        have hv : x.val ≠ 0 := fun h => (Finset.mem_erase.mp hx).1 (Fin.ext h)
        omega⟩) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro a ha b hb hab
        have ha0 : a.val ≠ 0 := fun h => (Finset.mem_erase.mp ha).1 (Fin.ext h)
        have hb0 : b.val ≠ 0 := fun h => (Finset.mem_erase.mp hb).1 (Fin.ext h)
        have hv := congrArg Fin.val hab; dsimp only at hv
        exact Fin.ext (by omega)
      · intro j _
        refine ⟨⟨j.val + 1, by omega⟩, Finset.mem_erase.mpr ⟨by simp [i0, Fin.ext_iff], Finset.mem_univ _⟩,
          Fin.ext (by simp)⟩
      · intro x hx
        have hv : x.val ≠ 0 := fun h => (Finset.mem_erase.mp hx).1 (Fin.ext h)
        dsimp only [f]
        congr 1; congr 1; apply Fin.ext; dsimp; omega
    unfold statePar at hs
    rw [hsum, parBool_add] at hs
    have hp : ∀ b : Bool, parBool b.toNat = b := fun b => by cases b <;> rfl
    rw [hp] at hs
    cases h1 : s i0 <;> cases h2 : parBool (∑ j : Fin (w - 1), (f j).toNat) <;>
      rw [h1, h2] at hs <;> first | rfl | exact Bool.noConfusion hs
  · dsimp only [mkEven, f]
    rw [dif_neg hr]
    congr 1; apply Fin.ext; dsimp; omega

theorem winPar_step {n w : ℕ} (hn : 0 < n) (hw : 0 < w) (x : Fin n → Bool)
    (i : ℕ) (hiw : i + w < n) :
    statePar (fun r : Fin w => x ⟨i + 1 + r.val, by omega⟩) =
      xor (statePar (fun r : Fin w => x ⟨i + r.val, by omega⟩))
          (xor (x ⟨i, by omega⟩) (x ⟨i + w, hiw⟩)) := by
  unfold statePar
  have hL : (∑ r : Fin w, (x ⟨i + 1 + r.val, by omega⟩).toNat) =
      (∑ r : Fin (w - 1), (x ⟨i + 1 + r.val, by omega⟩).toNat) + (x ⟨i + w, hiw⟩).toNat := by
    let lastW : Fin w := ⟨w - 1, by omega⟩
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ lastW), Nat.add_comm]
    congr 1
    · refine Finset.sum_bij (fun r hr => ⟨r.val, by
        have hne : r ≠ lastW := (Finset.mem_erase.mp hr).1
        have hv : r.val ≠ w - 1 := fun h => hne (Fin.ext h)
        omega⟩) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro a _ b _ h
        have hv := congrArg Fin.val h
        exact Fin.ext hv
      · intro r _
        refine ⟨⟨r.val, by omega⟩, Finset.mem_erase.mpr ⟨by simp [lastW, Fin.ext_iff]; omega, Finset.mem_univ _⟩,
          Fin.ext rfl⟩
      · intro r _; rfl
    · congr 1; congr 1; apply Fin.ext; dsimp [lastW]; omega
  have hR : (∑ r : Fin w, (x ⟨i + r.val, by omega⟩).toNat) =
      (x ⟨i, by omega⟩).toNat + ∑ r : Fin (w - 1), (x ⟨i + 1 + r.val, by omega⟩).toNat := by
    let zeroW : Fin w := ⟨0, hw⟩
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ zeroW)]
    congr 1
    refine Finset.sum_bij (fun r hr => ⟨r.val - 1, by
      have hv : r.val ≠ 0 := fun h => (Finset.mem_erase.mp hr).1 (Fin.ext h)
      omega⟩) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro a ha b hb h
      have ha0 : a.val ≠ 0 := fun h => (Finset.mem_erase.mp ha).1 (Fin.ext h)
      have hb0 : b.val ≠ 0 := fun h => (Finset.mem_erase.mp hb).1 (Fin.ext h)
      have hv := congrArg Fin.val h; dsimp only at hv
      exact Fin.ext (by omega)
    · intro r _
      refine ⟨⟨r.val + 1, by omega⟩, Finset.mem_erase.mpr ⟨by simp [zeroW, Fin.ext_iff], Finset.mem_univ _⟩,
        Fin.ext (by simp)⟩
    · intro r hr
      have hv : r.val ≠ 0 := fun h => (Finset.mem_erase.mp hr).1 (Fin.ext h)
      congr 1; congr 1; apply Fin.ext; dsimp; omega
  rw [hL, hR, parBool_add, parBool_add]
  have hp : ∀ b : Bool, parBool b.toNat = b := fun b => by cases b <;> rfl
  rw [hp, hp]
  cases parBool (∑ r : Fin (w - 1), (x ⟨i + 1 + r.val, by omega⟩).toNat) <;>
    cases x ⟨i, by omega⟩ <;> cases x ⟨i + w, hiw⟩ <;> rfl

theorem case_parity_flip (n w : ℕ) (hn : 0 < n) (hw : 0 < w)
    (hge : w + 4 ≤ n) (hreg : n - w ≤ 8 ∨ n ≤ 32 * (n - w)) :
    let D := 2 ^ w
    let J := 2 ^ (min n (w + 1))
    let K := min (2 ^ n) (n * D)
    let Word := Fin n → Bool
    let Slot := Fin n × (Fin (w + 1) → Bool)
    ∃ (M : ℕ) (base : Slot → Bool) (port : Fin M → Slot)
        (code : Fin M → Word) (fixed : Finset Word),
      J ≤ M ∧ K ≤ 64 * M ∧ (n - w) * D ≤ 2 * M ∧ Function.Injective port ∧
      Function.Injective code ∧ (∀ i, base (port i) = false ∧ code i ∉ fixed) ∧
      (fixed.card = 0 ∨ fixed.card = D) ∧ (n ≤ w + 1 → M = 2 ^ n ∧ fixed = ∅) ∧
      ∀ enabled : Finset (Fin M), solSet n w hn (fun slot =>
        base slot || decide (slot ∈ enabled.image port)) = fixed ∪ enabled.image code := by
  intro D J K Word Slot
  let M := (n - w) * 2 ^ (w - 1)
  let eIdx : Fin M ≃ Fin (n - w) × (Fin (w - 1) → Bool) :=
    (Fintype.equivFinOfCardEq (by simp [M])).symm
  let base : Slot → Bool := fun slot =>
    if slot.1.val + w < n then slot.2 ⟨w, by omega⟩ == slot.2 ⟨0, by omega⟩ else true
  let portOf : Fin (n - w) × (Fin (w - 1) → Bool) → Slot := fun pf =>
    let s := mkEven hw pf.2
    (⟨pf.1.val, by omega⟩, fun j => if hj : j.val < w then s ⟨j.val, hj⟩ else !(s ⟨0, hw⟩))
  let idxW : ℕ → ℕ → Fin w := fun p j => ⟨(j + w - p % w) % w, Nat.mod_lt _ hw⟩
  have hidx_shift : ∀ p j : ℕ, idxW p (j + w) = idxW p j := by
    intro p j; apply Fin.ext
    dsimp only [idxW]
    have hlt : p % w < w := Nat.mod_lt _ hw
    have heq : j + w + w - p % w = (j + w - p % w) + w := by omega
    rw [heq, Nat.add_mod_right]
  have hidx_at : ∀ (p r : ℕ) (hr : r < w), idxW p (p + r) = ⟨r, hr⟩ := by
    intro p r hr; apply Fin.ext
    dsimp only [idxW]
    have hlt : p % w < w := Nat.mod_lt _ hw
    have hdiv : p = w * (p / w) + p % w := (Nat.div_add_mod p w).symm
    have heq : p + r + w - p % w = r + w * (p / w + 1) := by rw [Nat.mul_add, Nat.mul_one]; omega
    rw [heq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]
  have hidx_zero_iff : ∀ p j : ℕ, idxW p j = ⟨0, hw⟩ ↔ j % w = p % w := by
    intro p j
    have hlt : p % w < w := Nat.mod_lt _ hw
    have hltj : j % w < w := Nat.mod_lt _ hw
    constructor
    · intro h
      have hv := congrArg Fin.val h; dsimp only [idxW] at hv
      have hdiv : j = w * (j / w) + j % w := (Nat.div_add_mod j w).symm
      have heq : j + w - p % w = (j % w + w - p % w) + w * (j / w) := by omega
      rw [heq, Nat.add_mul_mod_self_left] at hv
      by_cases hle : p % w ≤ j % w
      · have h1 : j % w + w - p % w = (j % w - p % w) + w := by omega
        rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hv
        omega
      · rw [Nat.mod_eq_of_lt (by omega)] at hv
        omega
    · intro h
      apply Fin.ext; dsimp only [idxW]
      have hdiv : j = w * (j / w) + j % w := (Nat.div_add_mod j w).symm
      have heq : j + w - p % w = w * (j / w + 1) := by rw [Nat.mul_add, Nat.mul_one]; omega
      rw [heq, Nat.mul_mod_right]
  let codeOf : Fin (n - w) × (Fin (w - 1) → Bool) → Word := fun pf j =>
    let s := mkEven hw pf.2
    if pf.1.val + w ≤ j.val ∧ idxW pf.1.val j.val = ⟨0, hw⟩ then !(s ⟨0, hw⟩)
    else s (idxW pf.1.val j.val)
  let port : Fin M → Slot := fun k => portOf (eIdx k)
  let code : Fin M → Word := fun k => codeOf (eIdx k)
  let fixed : Finset Word :=
    Finset.univ.filter (fun x : Word => ∀ (i : Fin n) (hiw : i.val + w < n), x ⟨i.val + w, hiw⟩ = x i)
  have hcodeOf_win : ∀ pf : Fin (n - w) × (Fin (w - 1) → Bool),
      win n w hn (codeOf pf) ⟨pf.1.val, by omega⟩ = (portOf pf).2 := by
    intro ⟨p, f⟩
    funext j
    dsimp only [win, loc, codeOf, portOf]
    have hlt : p.val + j.val < n := by omega
    have hmod : (p.val + j.val) % n = p.val + j.val := Nat.mod_eq_of_lt hlt
    simp only [hmod]
    by_cases hj : j.val < w
    · rw [dif_pos hj]
      have hnot : ¬ (p.val + w ≤ p.val + j.val ∧ idxW p.val (p.val + j.val) = ⟨0, hw⟩) := by omega
      rw [if_neg hnot, hidx_at p.val j.val hj]
    · rw [dif_neg hj]
      have hjw : j.val = w := by omega
      have hcond : p.val + w ≤ p.val + j.val ∧ idxW p.val (p.val + j.val) = ⟨0, hw⟩ := by
        refine ⟨by omega, ?_⟩
        rw [hjw, hidx_shift]
        have h0 := hidx_at p.val 0 hw
        simpa using h0
      rw [if_pos hcond]
  have hcodeOf_step : ∀ (pf : Fin (n - w) × (Fin (w - 1) → Bool)) (i : Fin n) (hiw : i.val + w < n),
      i.val ≠ pf.1.val → codeOf pf ⟨i.val + w, hiw⟩ = codeOf pf i := by
    intro ⟨p, f⟩ i hiw hne
    dsimp only at hne
    dsimp only [codeOf]
    rw [hidx_shift]
    by_cases h0 : idxW p.val i.val = ⟨0, hw⟩
    · have hmod : i.val % w = p.val % w := (hidx_zero_iff p.val i.val).mp h0
      have hdiv_i : i.val = w * (i.val / w) + i.val % w := (Nat.div_add_mod i.val w).symm
      have hdiv_p : p.val = w * (p.val / w) + p.val % w := (Nat.div_add_mod p.val w).symm
      by_cases hlt : i.val < p.val
      · have hle : i.val + w ≤ p.val := by
          have : i.val / w + 1 ≤ p.val / w := by
            by_contra hge
            have : p.val / w ≤ i.val / w := by omega
            have : w * (p.val / w) ≤ w * (i.val / w) := Nat.mul_le_mul_left w this
            omega
          have hmul : w * (i.val / w + 1) ≤ w * (p.val / w) := Nat.mul_le_mul_left w this
          rw [Nat.mul_add, Nat.mul_one] at hmul
          omega
        have hc1 : ¬ (p.val + w ≤ i.val + w ∧ idxW p.val i.val = ⟨0, hw⟩) := by omega
        have hc2 : ¬ (p.val + w ≤ i.val ∧ idxW p.val i.val = ⟨0, hw⟩) := by omega
        rw [if_neg hc1, if_neg hc2]
      · have hge_p : p.val + w ≤ i.val := by
          have : p.val / w + 1 ≤ i.val / w := by
            by_contra hge
            have : i.val / w ≤ p.val / w := by omega
            have : w * (i.val / w) ≤ w * (p.val / w) := Nat.mul_le_mul_left w this
            omega
          have hmul : w * (p.val / w + 1) ≤ w * (i.val / w) := Nat.mul_le_mul_left w this
          rw [Nat.mul_add, Nat.mul_one] at hmul
          omega
        have hc1 : p.val + w ≤ i.val + w ∧ idxW p.val i.val = ⟨0, hw⟩ := ⟨by omega, h0⟩
        have hc2 : p.val + w ≤ i.val ∧ idxW p.val i.val = ⟨0, hw⟩ := ⟨hge_p, h0⟩
        rw [if_pos hc1, if_pos hc2]
    · have hc1 : ¬ (p.val + w ≤ i.val + w ∧ idxW p.val i.val = ⟨0, hw⟩) := fun h => h0 h.2
      have hc2 : ¬ (p.val + w ≤ i.val ∧ idxW p.val i.val = ⟨0, hw⟩) := fun h => h0 h.2
      rw [if_neg hc1, if_neg hc2]
  have hcodeOf_flip : ∀ pf : Fin (n - w) × (Fin (w - 1) → Bool),
      codeOf pf ⟨pf.1.val + w, by omega⟩ ≠ codeOf pf ⟨pf.1.val, by omega⟩ := by
    intro ⟨p, f⟩
    have hwin := hcodeOf_win (p, f)
    have h0 := congrFun hwin ⟨0, by omega⟩
    have hw' := congrFun hwin ⟨w, by omega⟩
    dsimp only [win, loc, portOf] at h0 hw'
    have hm0 : (p.val + 0) % n = p.val := Nat.mod_eq_of_lt (by omega)
    have hmw : (p.val + w) % n = p.val + w := Nat.mod_eq_of_lt (by omega)
    have hfin0 : (⟨(p.val + 0) % n, Nat.mod_lt _ hn⟩ : Fin n) = ⟨p.val, by omega⟩ := Fin.ext hm0
    have hfinw : (⟨(p.val + w) % n, Nat.mod_lt _ hn⟩ : Fin n) = ⟨p.val + w, by omega⟩ := Fin.ext hmw
    rw [hfin0, dif_pos hw] at h0
    rw [hfinw, dif_neg (by omega)] at hw'
    rw [h0, hw']
    cases mkEven hw f ⟨0, hw⟩ <;> decide
  have hport_inj : Function.Injective port := by
    intro a b hab
    apply eIdx.injective
    have h1 := congrArg Fin.val (Prod.ext_iff.mp hab).1
    dsimp only [port, portOf] at h1
    have hp : (eIdx a).1 = (eIdx b).1 := Fin.ext h1
    have h2 := (Prod.ext_iff.mp hab).2
    have hf : (eIdx a).2 = (eIdx b).2 := by
      apply mkEven_inj hw
      funext r
      have hr := congrFun h2 ⟨r.val, by omega⟩
      dsimp only [port, portOf] at hr
      rw [dif_pos r.isLt, dif_pos r.isLt] at hr
      exact hr
    exact Prod.ext hp hf
  have hcode_inj : Function.Injective code := by
    intro a b hab
    apply eIdx.injective
    have hp : (eIdx a).1 = (eIdx b).1 := by
      by_contra hne
      have hne_val : (eIdx a).1.val ≠ (eIdx b).1.val := fun h => hne (Fin.ext h)
      have ha_lt := (eIdx a).1.isLt
      have hstep := hcodeOf_step (eIdx b) ⟨(eIdx a).1.val, by omega⟩ (by dsimp; omega) hne_val
      have hfl := hcodeOf_flip (eIdx a)
      dsimp only [code] at hab
      rw [hab] at hfl
      exact hfl hstep
    have hwin : (portOf (eIdx a)).2 = (portOf (eIdx b)).2 := by
      have ha_lt := (eIdx a).1.isLt
      have hb_lt := (eIdx b).1.isLt
      have hfin : (⟨(eIdx a).1.val, by omega⟩ : Fin n) = ⟨(eIdx b).1.val, by omega⟩ :=
        Fin.ext (by have := congrArg Fin.val hp; exact this)
      rw [← hcodeOf_win (eIdx a), ← hcodeOf_win (eIdx b), hfin]
      dsimp only [code] at hab
      rw [hab]
    have hf : (eIdx a).2 = (eIdx b).2 := by
      apply mkEven_inj hw
      funext r
      have hr := congrFun hwin ⟨r.val, by omega⟩
      dsimp only [portOf] at hr
      rw [dif_pos r.isLt, dif_pos r.isLt] at hr
      exact hr
    exact Prod.ext hp hf
  have hfixed_card : fixed.card = D := by
    let mkFix : (Fin w → Bool) → Word := fun a j => a ⟨j.val % w, Nat.mod_lt _ hw⟩
    have hmk_inj : Function.Injective mkFix := by
      intro a b hab
      funext r
      have h := congrFun hab ⟨r.val, by omega⟩
      dsimp only [mkFix] at h
      have hmod : r.val % w = r.val := Nat.mod_eq_of_lt r.isLt
      have hfin : (⟨r.val % w, Nat.mod_lt _ hw⟩ : Fin w) = r := Fin.ext hmod
      rw [hfin] at h
      exact h
    have hfeq : fixed = Finset.univ.image mkFix := by
      ext x
      simp only [fixed, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro hper
        refine ⟨fun r => x ⟨r.val, by omega⟩, ?_⟩
        funext j
        dsimp only [mkFix]
        have hind : ∀ (m : ℕ) (hm : m < n), x ⟨m, hm⟩ = x ⟨m % w, by have := Nat.mod_lt m hw; omega⟩ := by
          intro m
          induction m using Nat.strong_induction_on with
          | ind m ih =>
            intro hm
            by_cases hmw : m < w
            · congr 1; apply Fin.ext; dsimp; exact (Nat.mod_eq_of_lt hmw).symm
            · have hsub : m - w < m := by omega
              have hstep := hper ⟨m - w, by omega⟩ (by dsimp; omega)
              have hadd : m - w + w = m := by omega
              have hfin : (⟨m - w + w, by omega⟩ : Fin n) = ⟨m, hm⟩ := Fin.ext hadd
              rw [hfin] at hstep
              rw [hstep, ih (m - w) hsub (by omega)]
              congr 1; apply Fin.ext; dsimp
              have : m = (m - w) + w := by omega
              conv_rhs => rw [this, Nat.add_mod_right]
        exact (hind j.val j.isLt).symm
      · rintro ⟨a, rfl⟩ i hiw
        dsimp only [mkFix]
        congr 1; apply Fin.ext; dsimp
        exact Nat.add_mod_right i.val w
    rw [hfeq, Finset.card_image_of_injective _ hmk_inj, Finset.card_univ, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin]
  have h2M : 2 * M = (n - w) * D := by
    dsimp only [M, D]
    have hpow : 2 ^ w = 2 * 2 ^ (w - 1) := by
      have hw1 : w = (w - 1) + 1 := by omega
      conv_lhs => rw [hw1, pow_succ']
    rw [hpow]; ring
  refine ⟨M, base, port, code, fixed, ?_, ?_, ?_, hport_inj, hcode_inj, ?_, ?_, ?_, ?_⟩
  · have hJ : J = 2 * D := by
      dsimp only [J, D]; rw [Nat.min_eq_right (by omega), pow_succ']
    have h4 : 4 * D ≤ (n - w) * D := Nat.mul_le_mul_right D (by omega)
    omega
  · rcases hreg with hle8 | hle32
    · have hK : K ≤ 2 ^ n := Nat.min_le_left _ _
      have hpow : 2 ^ n = 2 ^ (n - w) * D := by
        dsimp only [D]; rw [← pow_add]; congr 1; omega
      have h8 : 2 ^ (n - w) ≤ 32 * (n - w) := by
        have hd : n - w = 4 ∨ n - w = 5 ∨ n - w = 6 ∨ n - w = 7 ∨ n - w = 8 := by omega
        rcases hd with h | h | h | h | h <;> rw [h] <;> decide
      have : 2 ^ n ≤ 32 * ((n - w) * D) := by
        rw [hpow]
        calc 2 ^ (n - w) * D ≤ (32 * (n - w)) * D := Nat.mul_le_mul_right D h8
          _ = 32 * ((n - w) * D) := by ring
      omega
    · have hK : K ≤ n * D := Nat.min_le_right _ _
      have : n * D ≤ 32 * ((n - w) * D) := by
        calc n * D ≤ (32 * (n - w)) * D := Nat.mul_le_mul_right D hle32
          _ = 32 * ((n - w) * D) := by ring
      omega
  · omega
  · intro k
    refine ⟨?_, ?_⟩
    · dsimp only [base, port, portOf]
      have hlt : (eIdx k).1.val + w < n := by omega
      rw [if_pos hlt, dif_neg (by omega), dif_pos hw]
      cases mkEven hw (eIdx k).2 ⟨0, hw⟩ <;> rfl
    · intro hmem
      have hk_lt := (eIdx k).1.isLt
      have hper := (Finset.mem_filter.mp hmem).2 ⟨(eIdx k).1.val, by omega⟩ (by dsimp; omega)
      exact hcodeOf_flip (eIdx k) hper
  · right; exact hfixed_card
  · intro hle; omega
  · intro enabled
    ext x
    simp only [solSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
      Finset.mem_image, Bool.or_eq_true, decide_eq_true_eq]
    constructor
    · intro hall
      have hport_step : ∀ (i : Fin n) (hiw : i.val + w < n),
          x ⟨i.val + w, hiw⟩ ≠ x i →
          ∃ k ∈ enabled, (eIdx k).1.val = i.val ∧ win n w hn x i = (port k).2 := by
        intro i hiw hdiff
        rcases hall i with hbase | ⟨k, hk, hpk⟩
        · exfalso
          dsimp only [base] at hbase
          rw [if_pos hiw] at hbase
          dsimp only [win, loc] at hbase
          have hm0 : (i.val + 0) % n = i.val := Nat.mod_eq_of_lt i.isLt
          have hmw : (i.val + w) % n = i.val + w := Nat.mod_eq_of_lt hiw
          have hf0 : (⟨(i.val + 0) % n, Nat.mod_lt _ hn⟩ : Fin n) = i := Fin.ext hm0
          have hfw : (⟨(i.val + w) % n, Nat.mod_lt _ hn⟩ : Fin n) = ⟨i.val + w, hiw⟩ := Fin.ext hmw
          rw [hf0, hfw] at hbase
          exact hdiff (beq_iff_eq.mp hbase)
        · have h1 := congrArg Fin.val (Prod.ext_iff.mp hpk).1
          dsimp only [port, portOf] at h1
          exact ⟨k, hk, h1, (Prod.ext_iff.mp hpk).2.symm⟩
      have hport_even : ∀ (i : Fin n) (hiw : i.val + w < n),
          x ⟨i.val + w, hiw⟩ ≠ x i →
          statePar (fun r : Fin w => x ⟨i.val + r.val, by omega⟩) = false := by
        intro i hiw hdiff
        obtain ⟨k, _, hki, hwin⟩ := hport_step i hiw hdiff
        have hseq : (fun r : Fin w => x ⟨i.val + r.val, by omega⟩) = mkEven hw (eIdx k).2 := by
          funext r
          have hr := congrFun hwin ⟨r.val, by omega⟩
          dsimp only [win, loc, port, portOf] at hr
          have hmr : (i.val + r.val) % n = i.val + r.val := Nat.mod_eq_of_lt (by omega)
          have hfr : (⟨(i.val + r.val) % n, Nat.mod_lt _ hn⟩ : Fin n) = ⟨i.val + r.val, by omega⟩ := Fin.ext hmr
          rw [hfr, dif_pos r.isLt] at hr
          exact hr
        rw [hseq]
        exact statePar_mkEven hw (eIdx k).2
      have huniq_flip : ∀ (i₁ i₂ : Fin n) (h1 : i₁.val + w < n) (h2 : i₂.val + w < n),
          x ⟨i₁.val + w, h1⟩ ≠ x i₁ → x ⟨i₂.val + w, h2⟩ ≠ x i₂ → i₁ = i₂ := by
        intro i₁ i₂ h1 h2 hd1 hd2
        by_contra hne
        wlog hlt : i₁.val < i₂.val generalizing i₁ i₂ h1 h2 hd1 hd2
        · exact this i₂ i₁ h2 h1 hd2 hd1 (Ne.symm hne) (by omega)
        let P_even : ℕ → Prop := fun t => i₁.val < t ∧ ∃ ht : t + w ≤ n,
          statePar (fun r : Fin w => x ⟨t + r.val, by omega⟩) = false
        have hex_t : ∃ t, P_even t := ⟨i₂.val, hlt, by omega, hport_even i₂ h2 hd2⟩
        let t₀ := Nat.find hex_t
        have ht₀ : P_even t₀ := Nat.find_spec hex_t
        have ht₀_le : t₀ + w ≤ n := ht₀.2.1
        have ht₀_min : ∀ t < t₀, ¬ P_even t := fun t ht => Nat.find_min hex_t ht
        have hp1 : statePar (fun r : Fin w => x ⟨i₁.val + 1 + r.val, by omega⟩) = true := by
          rw [winPar_step hn hw x i₁.val h1, hport_even i₁ h1 hd1]
          cases hxa : x ⟨i₁.val, by omega⟩ <;> cases hxb : x ⟨i₁.val + w, h1⟩
          · exact absurd (hxb.trans hxa.symm) hd1
          · rfl
          · rfl
          · exact absurd (hxb.trans hxa.symm) hd1
        have ht₀_gt : i₁.val + 1 < t₀ := by
          by_contra hle
          have heq : t₀ = i₁.val + 1 := by omega
          have hpar := ht₀.2.2
          have hpar' : statePar (fun r : Fin w => x ⟨i₁.val + 1 + r.val, by omega⟩) = false := by
            simpa only [heq] using hpar
          rw [hp1] at hpar'
          exact Bool.noConfusion hpar'
        have hprev_true : statePar (fun r : Fin w => x ⟨(t₀ - 1) + r.val, by omega⟩) = true := by
          have hnot := ht₀_min (t₀ - 1) (by omega)
          dsimp only [P_even] at hnot
          cases hv : statePar (fun r : Fin w => x ⟨(t₀ - 1) + r.val, by omega⟩)
          · exfalso; exact hnot ⟨by omega, by omega, hv⟩
          · rfl
        have hstep_prev := winPar_step hn hw x (t₀ - 1) (by omega)
        have heq_t : t₀ - 1 + 1 = t₀ := by omega
        have ht0_f : statePar (fun r : Fin w => x ⟨(t₀ - 1) + 1 + r.val, by omega⟩) = false := by
          simpa only [heq_t] using ht₀.2.2
        rw [ht0_f, hprev_true] at hstep_prev
        have hdiff_prev : x ⟨(t₀ - 1) + w, by omega⟩ ≠ x ⟨t₀ - 1, by omega⟩ := by
          intro heq
          rw [heq] at hstep_prev
          cases x ⟨t₀ - 1, by omega⟩ <;> simp at hstep_prev
        have heven_prev := hport_even ⟨t₀ - 1, by omega⟩ (by dsimp; omega) hdiff_prev
        rw [hprev_true] at heven_prev
        exact Bool.noConfusion heven_prev
      by_cases hfix : ∀ (i : Fin n) (hiw : i.val + w < n), x ⟨i.val + w, hiw⟩ = x i
      · left; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfix⟩
      · right
        push Not at hfix
        obtain ⟨i₀, hi0w, hdiff0⟩ := hfix
        obtain ⟨k, hk, hki0, hwin0⟩ := hport_step i₀ hi0w hdiff0
        refine ⟨k, hk, ?_⟩
        have hagree_all : ∀ j : Fin n, code k j = x j := by
          have hagree_win : ∀ r : Fin w, code k ⟨i₀.val + r.val, by omega⟩ = x ⟨i₀.val + r.val, by omega⟩ := by
            intro r
            have h1 := congrFun (hcodeOf_win (eIdx k)) ⟨r.val, by omega⟩
            have h2 := congrFun hwin0 ⟨r.val, by omega⟩
            dsimp only [win, loc, port] at h1 h2
            rw [hki0] at h1
            have hmr : (i₀.val + r.val) % n = i₀.val + r.val := Nat.mod_eq_of_lt (by omega)
            have hfr : (⟨(i₀.val + r.val) % n, Nat.mod_lt _ hn⟩ : Fin n) = ⟨i₀.val + r.val, by omega⟩ := Fin.ext hmr
            rw [hfr] at h1 h2
            dsimp only [code]
            exact h1.trans h2.symm
          have hagree_w : code k ⟨i₀.val + w, hi0w⟩ = x ⟨i₀.val + w, hi0w⟩ := by
            have h1 := congrFun (hcodeOf_win (eIdx k)) ⟨w, by omega⟩
            have h2 := congrFun hwin0 ⟨w, by omega⟩
            dsimp only [win, loc, port] at h1 h2
            rw [hki0] at h1
            have hmw : (i₀.val + w) % n = i₀.val + w := Nat.mod_eq_of_lt hi0w
            have hfw : (⟨(i₀.val + w) % n, Nat.mod_lt _ hn⟩ : Fin n) = ⟨i₀.val + w, hi0w⟩ := Fin.ext hmw
            rw [hfw] at h1 h2
            dsimp only [code]
            exact h1.trans h2.symm
          have hstep_eq : ∀ (i : Fin n) (hiw : i.val + w < n), i.val ≠ i₀.val →
              x ⟨i.val + w, hiw⟩ = x i := by
            intro i hiw hne
            by_contra hdiff
            exact hne (congrArg Fin.val (huniq_flip i i₀ hiw hi0w hdiff hdiff0))
          have hup : ∀ (d : ℕ) (hd : i₀.val + d < n), code k ⟨i₀.val + d, hd⟩ = x ⟨i₀.val + d, hd⟩ := by
            intro d
            induction d using Nat.strong_induction_on with
            | ind d ih =>
              intro hd
              by_cases hdw : d < w
              · exact hagree_win ⟨d, hdw⟩
              · by_cases hdweq : d = w
                · subst hdweq; exact hagree_w
                · have hprev_ne : i₀.val + (d - w) ≠ i₀.val := by omega
                  have h1 := hcodeOf_step (eIdx k) ⟨i₀.val + (d - w), by omega⟩ (by dsimp; omega) (by dsimp; omega)
                  have h2 := hstep_eq ⟨i₀.val + (d - w), by omega⟩ (by dsimp; omega) hprev_ne
                  have hfin : (⟨i₀.val + (d - w) + w, by omega⟩ : Fin n) = ⟨i₀.val + d, hd⟩ :=
                    Fin.ext (by dsimp; omega)
                  rw [hfin] at h1 h2
                  dsimp only [code]
                  rw [h1, h2]
                  exact ih (d - w) (by omega) (by omega)
          have hdown : ∀ (d : ℕ) (hd : d ≤ i₀.val),
              code k ⟨i₀.val - d, by omega⟩ = x ⟨i₀.val - d, by omega⟩ := by
            intro d
            induction d using Nat.strong_induction_on with
            | ind d ih =>
              intro hd
              by_cases hd0 : d = 0
              · subst hd0; simpa using hagree_win ⟨0, hw⟩
              · have hne : i₀.val - d ≠ i₀.val := by omega
                have h1 := hcodeOf_step (eIdx k) ⟨i₀.val - d, by omega⟩ (by dsimp; omega) (by dsimp; omega)
                have h2 := hstep_eq ⟨i₀.val - d, by omega⟩ (by dsimp; omega) hne
                dsimp only [code]
                rw [← h1, ← h2]
                by_cases hdw : d ≤ w
                · have hfin : (⟨i₀.val - d + w, by omega⟩ : Fin n) = ⟨i₀.val + (w - d), by omega⟩ :=
                    Fin.ext (by dsimp; omega)
                  rw [hfin]
                  exact hagree_win ⟨w - d, by omega⟩
                · have hfin : (⟨i₀.val - d + w, by omega⟩ : Fin n) = ⟨i₀.val - (d - w), by omega⟩ :=
                    Fin.ext (by dsimp; omega)
                  rw [hfin]
                  exact ih (d - w) (by omega) (by omega)
          intro j
          by_cases hle : i₀.val ≤ j.val
          · have hfin : (⟨i₀.val + (j.val - i₀.val), by omega⟩ : Fin n) = j := Fin.ext (by dsimp; omega)
            rw [← hfin]; exact hup (j.val - i₀.val) (by omega)
          · have hfin : (⟨i₀.val - (i₀.val - j.val), by omega⟩ : Fin n) = j := Fin.ext (by dsimp; omega)
            rw [← hfin]; exact hdown (i₀.val - j.val) (by omega)
        funext j; exact hagree_all j
    · rintro (hfix | ⟨k, hk, rfl⟩) i
      · left
        dsimp only [base]
        by_cases hiw : i.val + w < n
        · rw [if_pos hiw]
          dsimp only [win, loc]
          have hm0 : (i.val + 0) % n = i.val := Nat.mod_eq_of_lt i.isLt
          have hmw : (i.val + w) % n = i.val + w := Nat.mod_eq_of_lt hiw
          have hf0 : (⟨(i.val + 0) % n, Nat.mod_lt _ hn⟩ : Fin n) = i := Fin.ext hm0
          have hfw : (⟨(i.val + w) % n, Nat.mod_lt _ hn⟩ : Fin n) = ⟨i.val + w, hiw⟩ := Fin.ext hmw
          rw [hf0, hfw]
          have hper := (Finset.mem_filter.mp hfix).2 i hiw
          simp [hper]
        · rw [if_neg hiw]
      · by_cases hip : i.val = (eIdx k).1.val
        · right
          refine ⟨k, hk, ?_⟩
          apply Prod.ext
          · apply Fin.ext; dsimp only [port, portOf]; exact hip.symm
          · have hi_eq : i = ⟨(eIdx k).1.val, by omega⟩ := Fin.ext hip
            rw [hi_eq]
            exact (hcodeOf_win (eIdx k)).symm
        · left
          dsimp only [base]
          by_cases hiw : i.val + w < n
          · rw [if_pos hiw]
            dsimp only [win, loc, code]
            have hm0 : (i.val + 0) % n = i.val := Nat.mod_eq_of_lt i.isLt
            have hmw : (i.val + w) % n = i.val + w := Nat.mod_eq_of_lt hiw
            have hf0 : (⟨(i.val + 0) % n, Nat.mod_lt _ hn⟩ : Fin n) = i := Fin.ext hm0
            have hfw : (⟨(i.val + w) % n, Nat.mod_lt _ hn⟩ : Fin n) = ⟨i.val + w, hiw⟩ := Fin.ext hmw
            rw [hf0, hfw, hcodeOf_step (eIdx k) i hiw hip]
            simp
          · rw [if_neg hiw]

theorem pow2_ge_32_mul (d : ℕ) (hd : 9 ≤ d) : 32 * d ≤ 2 ^ d := by
  induction d with
  | zero => omega
  | succ d ih =>
    by_cases h9 : d = 8
    · subst h9; decide
    · have hd9 : 9 ≤ d := by omega
      have hih := ih hd9
      rw [pow_succ']
      omega

theorem pow2_gt_4_mul_large (k : ℕ) (hk : 16 ≤ k) : 4 * (16 * k + 15) < 2 ^ k := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases h16 : k = 15
    · subst h16; decide
    · have hk16 : 16 ≤ k := by omega
      have hih := ih hk16
      rw [pow_succ']
      omega

theorem case_large_dense (n w : ℕ) (hn : 0 < n) (hw : 0 < w)
    (hd9 : 9 ≤ n - w) (h32 : 32 * (n - w) < n) :
    let D := 2 ^ w
    let J := 2 ^ (min n (w + 1))
    let K := min (2 ^ n) (n * D)
    let Word := Fin n → Bool
    let Slot := Fin n × (Fin (w + 1) → Bool)
    ∃ (M : ℕ) (base : Slot → Bool) (port : Fin M → Slot)
        (code : Fin M → Word) (fixed : Finset Word),
      J ≤ M ∧ K ≤ 64 * M ∧ (n - w) * D ≤ 2 * M ∧ Function.Injective port ∧
      Function.Injective code ∧ (∀ i, base (port i) = false ∧ code i ∉ fixed) ∧
      (fixed.card = 0 ∨ fixed.card = D) ∧ (n ≤ w + 1 → M = 2 ^ n ∧ fixed = ∅) ∧
      ∀ enabled : Finset (Fin M), solSet n w hn (fun slot =>
        base slot || decide (slot ∈ enabled.image port)) = fixed ∪ enabled.image code := by
  intro D J K Word Slot
  let h := n - w - 1
  have hh8 : 8 ≤ h := by omega
  have hnw : n - h = w + 1 := by omega
  have hn288 : 288 < n := by omega
  let t0 := Nat.clog 2 (2 * n)
  let t := max h t0
  have hht : h ≤ t := le_max_left h t0
  have h2n_le : 2 * n ≤ 2 ^ t := by
    have h1 : 2 * n ≤ 2 ^ t0 := Nat.le_pow_clog (by omega : 1 < 2) (2 * n)
    exact h1.trans (Nat.pow_le_pow_right (by omega) (le_max_right h t0))
  have ht_pos : 0 < t := by omega
  have ht_lt_div : t + h + 2 < n / 2 := by
    have hsmall_t0 : t0 ≤ n / 16 := by
      apply Nat.clog_le_of_le_pow
      have hk16 : 16 ≤ n / 16 := by omega
      have hp := pow2_gt_4_mul_large (n / 16) hk16
      have hdiv : n ≤ 16 * (n / 16) + 15 := by omega
      omega
    have hsmall_h : h < n / 32 := by omega
    have : t ≤ n / 16 := max_le (by omega) hsmall_t0
    omega
  have htn : t + 3 ≤ n := by omega
  let sites : Finset (Fin n) := Finset.univ.filter (fun i : Fin n => i.val < n / 2)
  have hsites_card : sites.card = n / 2 := by
    have hbij : sites = (Finset.univ : Finset (Fin (n / 2))).image (fun j => ⟨j.val, by omega⟩) := by
      ext i
      simp only [sites, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro hi; exact ⟨⟨i.val, hi⟩, Fin.ext rfl⟩
      · rintro ⟨j, rfl⟩; exact j.isLt
    have hinj_s : Function.Injective (fun j : Fin (n / 2) => (⟨j.val, by omega⟩ : Fin n)) :=
      fun a b hab => Fin.ext (by have := congrArg Fin.val hab; exact this)
    rw [hbij, Finset.card_image_of_injective _ hinj_s,
      Finset.card_univ, Fintype.card_fin]
  let pool : Finset Word := sites.biUnion (Good n t hn htn)
  let owner : ↥pool → Fin n := fun z =>
    Classical.choose (Finset.mem_biUnion.mp z.property)
  have howner_site : ∀ z : ↥pool, owner z ∈ sites := fun z =>
    (Classical.choose_spec (Finset.mem_biUnion.mp z.property)).1
  have howner_good : ∀ z : ↥pool, z.val ∈ Good n t hn htn (owner z) := fun z =>
    (Classical.choose_spec (Finset.mem_biUnion.mp z.property)).2
  have howner_eq : ∀ (z : ↥pool) (i : Fin n), z.val ∈ Good n t hn htn i → owner z = i :=
    fun z i hzi => good_unique_site n t hn htn ht_pos (howner_good z) hzi
  have hpool_card : (n / 2) * 2 ^ (n - t - 3) ≤ pool.card := by
    have hdisj : Set.PairwiseDisjoint (sites : Set (Fin n)) (Good n t hn htn) := by
      intro i _ j _ hij
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro w hwi hwj
      exact hij (good_unique_site n t hn htn ht_pos hwi hwj)
    rw [Finset.card_biUnion hdisj]
    calc (n / 2) * 2 ^ (n - t - 3)
        = sites.card * 2 ^ (n - t - 3) := by rw [hsites_card]
      _ = ∑ _i ∈ sites, 2 ^ (n - t - 3) := by simp
      _ ≤ ∑ i ∈ sites, (Good n t hn htn i).card := Finset.sum_le_sum fun i _ => by
            rw [card_Good]; exact card_Good0 n t hn htn h2n_le
  let M := pool.card
  let ePool : Fin M ≃ ↥pool := (Fintype.equivFinOfCardEq (by simp [M])).symm
  let code : Fin M → Word := fun k => (ePool k).val
  let port : Fin M → Slot := fun k => (owner (ePool k), win n w hn (code k) (owner (ePool k)))
  let base : Slot → Bool := fun slot =>
    decide ((∃ a ∈ pool, slot.2 = win n w hn a slot.1) ∧ ∀ k : Fin M, port k ≠ slot)
  have huniq_pool : ∀ (a b : ↥pool),
      win n w hn a.val (owner a) = win n w hn b.val (owner a) → a = b := by
    intro a b hwin
    let i := owner a
    let va := shift n hn i a.val
    let vb := shift n hn i b.val
    have hva : va ∈ Good0 n t hn htn := (mem_Good_iff n t hn htn i a.val).mp (howner_good a)
    have hagree : ∀ j : Fin (n - h), a.val (loc n hn (i.val + j.val)) = b.val (loc n hn (i.val + j.val)) := by
      intro j
      have hj := congrFun hwin ⟨j.val, by omega⟩
      exact hj
    have hvb_exists : ∃ s : Fin n, hasRun n t hn vb s := by
      have hbm : shift n hn (owner b) b.val ∈ Good0 n t hn htn :=
        (mem_Good_iff n t hn htn (owner b) b.val).mp (howner_good b)
      have hrb : hasRun n t hn b.val (loc n hn ((owner b).val + (n - t))) :=
        (hasRun_shift n t hn (owner b) b.val ⟨n - t, by omega⟩).mp
          ((good0_hasRun_iff n t hn htn hbm ⟨n - t, by omega⟩).mpr rfl)
      refine ⟨loc n hn ((owner b).val + (n - t) + (n - i.val)), ?_⟩
      rw [hasRun_shift]
      have hloc : loc n hn (i.val + (loc n hn ((owner b).val + (n - t) + (n - i.val))).val) =
          loc n hn ((owner b).val + (n - t)) := by
        apply Fin.ext
        change (i.val + ((owner b).val + (n - t) + (n - i.val)) % n) % n =
          ((owner b).val + (n - t)) % n
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        have hsum : i.val + ((owner b).val + (n - t) + (n - i.val)) =
            (owner b).val + (n - t) + n := by omega
        rw [hsum, Nat.add_mod_right]
      rw [hloc]; exact hrb
    have hfalse_imp : ∀ x : Fin n, vb x = false → va x = false := by
      intro x hxf
      by_cases hlt : x.val < n - h
      · have hag := hagree ⟨x.val, hlt⟩
        change va x = vb x at hag
        rw [hag, hxf]
      · have hvP := (Finset.mem_filter.mp hva).1
        have hvz := (Finset.mem_filter.mp hvP).2.2.2
        have hklt : x.val - (n - t) < t := by omega
        have hkx : (⟨n - t + (x.val - (n - t)), by omega⟩ : Fin n) = x := Fin.ext (by dsimp; omega)
        have hz := hvz ⟨x.val - (n - t), hklt⟩
        rw [hkx] at hz; exact hz
    rcases hvb_exists with ⟨sb, hsb⟩
    have hsa : hasRun n t hn va sb := fun k => hfalse_imp _ (hsb k)
    have hsb_val : sb.val = n - t := (good0_hasRun_iff n t hn htn hva sb).mp hsa
    have hv_eq : va = vb := by
      funext x
      by_cases hlt : x.val < n - h
      · exact hagree ⟨x.val, hlt⟩
      · have hklt : x.val - (n - t) < t := by omega
        have hloc : loc n hn (sb.val + (x.val - (n - t))) = x := by
          apply Fin.ext
          change (sb.val + (x.val - (n - t))) % n = x.val
          rw [hsb_val]
          have hsum : n - t + (x.val - (n - t)) = x.val := by omega
          rw [hsum, Nat.mod_eq_of_lt x.isLt]
        have hbx := hsb ⟨x.val - (n - t), hklt⟩
        rw [hloc] at hbx
        rw [hfalse_imp x hbx, hbx]
    exact Subtype.ext (shift_injective n hn i hv_eq)
  have hcode_inj : Function.Injective code := fun a b hab => ePool.injective (Subtype.ext hab)
  have hport_inj : Function.Injective port := by
    intro a b hab
    have h1 : owner (ePool a) = owner (ePool b) := (Prod.ext_iff.mp hab).1
    have h2 : win n w hn (code a) (owner (ePool a)) = win n w hn (code b) (owner (ePool b)) :=
      (Prod.ext_iff.mp hab).2
    rw [← h1] at h2
    exact ePool.injective (huniq_pool (ePool a) (ePool b) h2)
  have hK64 : K ≤ 64 * M ∧ (n - w) * D ≤ 2 * M := by
    by_cases hth : t = h
    · have hnt3 : n - t - 3 = w - 2 := by omega
      have hM : (n / 2) * 2 ^ (w - 2) ≤ M := by rw [← hnt3]; exact hpool_card
      have hD4 : D = 4 * 2 ^ (w - 2) := by
        dsimp only [D]; have hw2 : w = (w - 2) + 2 := by omega
        conv_lhs => rw [hw2, pow_add]
        ring
      have hn_half : n ≤ 2 * (n / 2) + 1 := by omega
      constructor
      · have hK : K ≤ n * D := Nat.min_le_right _ _
        have h1 : 64 * M ≥ 16 * (n / 2) * D := by
          calc 64 * M ≥ 64 * ((n / 2) * 2 ^ (w - 2)) := Nat.mul_le_mul_left 64 hM
            _ = 16 * (n / 2) * (4 * 2 ^ (w - 2)) := by ring
            _ = 16 * (n / 2) * D := by rw [← hD4]
        have h2 : n * D ≤ 16 * (n / 2) * D := Nat.mul_le_mul_right D (by omega)
        omega
      · have h1 : 2 * M * 2 ≥ (n / 2) * D := by
          calc 2 * M * 2 = 4 * M := by ring
            _ ≥ 4 * ((n / 2) * 2 ^ (w - 2)) := Nat.mul_le_mul_left 4 hM
            _ = (n / 2) * (4 * 2 ^ (w - 2)) := by ring
            _ = (n / 2) * D := by rw [← hD4]
        have h2 : 2 * (n - w) ≤ n / 2 := by omega
        have h3 : 2 * ((n - w) * D) ≤ (n / 2) * D := by
          calc 2 * ((n - w) * D) = (2 * (n - w)) * D := by ring
            _ ≤ (n / 2) * D := Nat.mul_le_mul_right D h2
        omega
    · have ht_eq : t = t0 := by omega
      have ht_ge3 : 3 ≤ t := by omega
      have hprev : 2 ^ (t - 1) < 2 * n := by
        by_contra hge_p
        have hle_t0 : t0 ≤ t - 1 := Nat.clog_le_of_le_pow (by omega)
        omega
      have hpow_le : 2 ^ t ≤ 8 * (n / 2) := by
        have hdiv4 : 4 ∣ 2 ^ (t - 1) := by
          have : t - 1 = (t - 3) + 2 := by omega
          rw [this, pow_add]; exact ⟨2 ^ (t - 3), by ring⟩
        obtain ⟨q, hq⟩ := hdiv4
        have hq_le : 4 * q ≤ 4 * (n / 2) := by omega
        have ht_exp : 2 ^ t = 2 * 2 ^ (t - 1) := by
          have : t = (t - 1) + 1 := by omega
          conv_lhs => rw [this, pow_succ']
        rw [ht_exp, hq]
        omega
      have h2n_64M : 2 ^ n ≤ 64 * M := by
        have h2n_split : 2 ^ n = 2 ^ (n - 3) * 8 := by
          have hn3 : n = (n - 3) + 3 := by omega
          conv_lhs => rw [hn3, pow_add]
          rfl
        have hmul : 2 ^ n * 2 ^ t ≤ (64 * M) * 2 ^ t := by
          calc 2 ^ n * 2 ^ t
              ≤ 2 ^ n * (8 * (n / 2)) := Nat.mul_le_mul_left _ hpow_le
            _ = 64 * ((n / 2) * 2 ^ (n - 3)) := by rw [h2n_split]; ring
            _ = 64 * ((n / 2) * (2 ^ (n - t - 3) * 2 ^ t)) := by
                rw [← pow_add]; congr 3; omega
            _ = (64 * ((n / 2) * 2 ^ (n - t - 3))) * 2 ^ t := by ring
            _ ≤ (64 * M) * 2 ^ t := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 64 hpool_card)
        exact Nat.le_of_mul_le_mul_right hmul (by positivity)
      constructor
      · exact (Nat.min_le_left _ _).trans h2n_64M
      · have h32d := pow2_ge_32_mul (n - w) hd9
        have hpow_split : 2 ^ n = 2 ^ (n - w) * D := by
          dsimp only [D]; rw [← pow_add]; congr 1; omega
        have h1 : 32 * ((n - w) * D) ≤ 64 * M := by
          calc 32 * ((n - w) * D) = (32 * (n - w)) * D := by ring
            _ ≤ 2 ^ (n - w) * D := Nat.mul_le_mul_right D h32d
            _ = 2 ^ n := hpow_split.symm
            _ ≤ 64 * M := h2n_64M
        omega
  refine ⟨M, base, port, code, ∅, ?_, hK64.1, hK64.2, hport_inj, hcode_inj, ?_, ?_, ?_, ?_⟩
  · have hJ : J = 2 * D := by dsimp only [J, D]; rw [Nat.min_eq_right (by omega), pow_succ']
    have : 9 * D ≤ (n - w) * D := Nat.mul_le_mul_right D hd9
    omega
  · intro k
    exact ⟨by simp [base], Finset.notMem_empty _⟩
  · left; rfl
  · intro hle; omega
  · intro enabled
    ext y
    simp only [solSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.empty_union,
      Finset.mem_image, Bool.or_eq_true, decide_eq_true_eq]
    constructor
    · intro hall
      have hmatch : ∀ j : Fin n, ∃ a : ↥pool, win n w hn y j = win n w hn a.val j := by
        intro j
        rcases hall j with hbase | ⟨k, _, hpk⟩
        · simp only [base, decide_eq_true_eq] at hbase
          obtain ⟨⟨a, hap, hwin⟩, _⟩ := hbase
          exact ⟨⟨a, hap⟩, hwin⟩
        · have h1 : owner (ePool k) = j := (Prod.ext_iff.mp hpk).1
          have h2 : win n w hn (code k) (owner (ePool k)) = win n w hn y j := (Prod.ext_iff.mp hpk).2
          rw [h1] at h2
          exact ⟨ePool k, h2.symm⟩
      let jstar : Fin n := ⟨n / 2 + h, by omega⟩
      obtain ⟨astar, hastar⟩ := hmatch jstar
      let istar : Fin n := owner astar
      have histar_lt : istar.val < n / 2 := (Finset.mem_filter.mp (howner_site astar)).2
      have hin_jstar : ∀ x : Fin n, x.val < n / 2 ∨ n / 2 + h ≤ x.val → y x = astar.val x := by
        intro x hx
        rcases hx with hlt | hge
        · let off : ℕ := n - (n / 2 + h) + x.val
          have hoff : off < w + 1 := by omega
          have hv := congrFun hastar ⟨off, hoff⟩
          dsimp only [win, loc, jstar] at hv
          have hsum : n / 2 + h + off = x.val + n := by omega
          have hfin : (⟨(n / 2 + h + off) % n, Nat.mod_lt _ hn⟩ : Fin n) = x :=
            Fin.ext (by dsimp; rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt x.isLt])
          rw [hfin] at hv; exact hv
        · let off : ℕ := x.val - (n / 2 + h)
          have hoff : off < w + 1 := by omega
          have hv := congrFun hastar ⟨off, hoff⟩
          dsimp only [win, loc, jstar] at hv
          have hsum : n / 2 + h + off = x.val := by omega
          have hfin : (⟨(n / 2 + h + off) % n, Nat.mod_lt _ hn⟩ : Fin n) = x :=
            Fin.ext (by dsimp; rw [hsum, Nat.mod_eq_of_lt x.isLt])
          rw [hfin] at hv; exact hv
      have hsite_in_jstar : ∀ (i : Fin n), i.val < n / 2 → ∀ r : ℕ, r ≤ t + 1 →
          (loc n hn (i.val + (n - r))).val < n / 2 ∨ n / 2 + h ≤ (loc n hn (i.val + (n - r))).val := by
        intro i hi r hr
        dsimp only [loc]
        by_cases hri : r ≤ i.val
        · left
          have h1 : i.val + (n - r) = (i.val - r) + n := by omega
          rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
        · right
          have h1 : i.val + (n - r) < n := by omega
          rw [Nat.mod_eq_of_lt h1]; omega
      obtain ⟨b, hb⟩ := hmatch istar
      let ib : Fin n := owner b
      have hib_lt : ib.val < n / 2 := (Finset.mem_filter.mp (howner_site b)).2
      have ha_good0 : shift n hn istar astar.val ∈ Good0 n t hn htn :=
        (mem_Good_iff n t hn htn istar astar.val).mp (howner_good astar)
      have hb_good0 : shift n hn ib b.val ∈ Good0 n t hn htn :=
        (mem_Good_iff n t hn htn ib b.val).mp (howner_good b)
      have ha_val0 : astar.val istar = true := by
        have hvP := (Finset.mem_filter.mp ha_good0).1
        have hv0 := (Finset.mem_filter.mp hvP).2.1
        dsimp only [shift, loc] at hv0
        have hf : (⟨(istar.val + 0) % n, Nat.mod_lt _ hn⟩ : Fin n) = istar :=
          Fin.ext (by dsimp; rw [Nat.mod_eq_of_lt istar.isLt])
        rw [hf] at hv0; exact hv0
      have ha_flank : astar.val (loc n hn (istar.val + (n - t - 1))) = true := by
        have hvP := (Finset.mem_filter.mp ha_good0).1
        exact (Finset.mem_filter.mp hvP).2.2.1
      have ha_zero : ∀ r : ℕ, 1 ≤ r → r ≤ t → astar.val (loc n hn (istar.val + (n - r))) = false := by
        intro r hr1 hrt
        have hvP := (Finset.mem_filter.mp ha_good0).1
        have hvz := (Finset.mem_filter.mp hvP).2.2.2 ⟨t - r, by omega⟩
        dsimp only [shift] at hvz
        have heq : loc n hn (istar.val + (n - t + (t - r))) = loc n hn (istar.val + (n - r)) := by
          congr 1; omega
        rw [heq] at hvz; exact hvz
      have hb_zero : ∀ r : ℕ, 1 ≤ r → r ≤ t → b.val (loc n hn (ib.val + (n - r))) = false := by
        intro r hr1 hrt
        have hvP := (Finset.mem_filter.mp hb_good0).1
        have hvz := (Finset.mem_filter.mp hvP).2.2.2 ⟨t - r, by omega⟩
        dsimp only [shift] at hvz
        have heq : loc n hn (ib.val + (n - t + (t - r))) = loc n hn (ib.val + (n - r)) := by
          congr 1; omega
        rw [heq] at hvz; exact hvz
      have hin_istar : ∀ off : ℕ, off < w + 1 →
          y (loc n hn (istar.val + off)) = b.val (loc n hn (istar.val + off)) := fun off hoff =>
        congrFun hb ⟨off, hoff⟩
      have hib_eq : ib = istar := by
        by_contra hne
        by_cases hall_in : ∀ r : ℕ, 1 ≤ r → r ≤ t →
            (loc n hn (ib.val + (n - r) + (n - istar.val))).val < w + 1
        · have hrun : hasRun n t hn astar.val (loc n hn (ib.val + (n - t))) := by
            intro r
            have hloc1 : loc n hn ((loc n hn (ib.val + (n - t))).val + r.val) =
                loc n hn (ib.val + (n - (t - r.val))) := by
              apply Fin.ext
              change ((ib.val + (n - t)) % n + r.val) % n = (ib.val + (n - (t - r.val))) % n
              rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
              congr 1; omega
            rw [hloc1]
            let r' := t - r.val
            have hr'1 : 1 ≤ r' := by omega
            have hr't : r' ≤ t := by omega
            let off := (loc n hn (ib.val + (n - r') + (n - istar.val))).val
            have hoff : off < w + 1 := hall_in r' hr'1 hr't
            have hloc2 : loc n hn (istar.val + off) = loc n hn (ib.val + (n - r')) := by
              apply Fin.ext
              change (istar.val + (ib.val + (n - r') + (n - istar.val)) % n) % n = (ib.val + (n - r')) % n
              rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
              have hsum : istar.val + (ib.val + (n - r') + (n - istar.val)) = ib.val + (n - r') + n := by omega
              rw [hsum, Nat.add_mod_right]
            have hya := hin_jstar (loc n hn (ib.val + (n - r'))) (hsite_in_jstar ib hib_lt r' (by omega))
            have hyb := hin_istar off hoff
            rw [hloc2] at hyb
            rw [← hya, hyb]
            exact hb_zero r' hr'1 hr't
          have hrun_s : hasRun n t hn (shift n hn istar astar.val)
              (loc n hn (ib.val + (n - t) + (n - istar.val))) := by
            rw [hasRun_shift]
            have hloc : loc n hn (istar.val + (loc n hn (ib.val + (n - t) + (n - istar.val))).val) =
                loc n hn (ib.val + (n - t)) := by
              apply Fin.ext
              change (istar.val + (ib.val + (n - t) + (n - istar.val)) % n) % n = (ib.val + (n - t)) % n
              rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
              have hsum : istar.val + (ib.val + (n - t) + (n - istar.val)) = ib.val + (n - t) + n := by omega
              rw [hsum, Nat.add_mod_right]
            rw [hloc]; exact hrun
          have heq := (good0_hasRun_iff n t hn htn ha_good0 _).mp hrun_s
          change (ib.val + (n - t) + (n - istar.val)) % n = n - t at heq
          have hmod : (ib.val + (n - istar.val)) % n = 0 := by
            have hstep : ((ib.val + (n - t) + (n - istar.val)) + t) % n = (n - t + t) % n := by
              calc ((ib.val + (n - t) + (n - istar.val)) + t) % n
                  = ((ib.val + (n - t) + (n - istar.val)) % n + t % n) % n := Nat.add_mod _ _ _
                _ = ((n - t) % n + t % n) % n := by rw [heq]; conv_rhs => rw [Nat.mod_eq_of_lt (show n - t < n by omega)]
                _ = (n - t + t) % n := (Nat.add_mod _ _ _).symm
            have hl : ib.val + (n - t) + (n - istar.val) + t = ib.val + (n - istar.val) + n := by omega
            have hr : n - t + t = n := by omega
            rw [hl, hr, Nat.add_mod_right, Nat.mod_self] at hstep; exact hstep
          have hij : ib.val = istar.val := by
            by_cases hle : istar.val ≤ ib.val
            · have h1 : ib.val + (n - istar.val) = (ib.val - istar.val) + n := by omega
              rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hmod; omega
            · rw [Nat.mod_eq_of_lt (by omega)] at hmod; omega
          exact hne (Fin.ext hij)
        · push Not at hall_in
          obtain ⟨rb, hrb1, hrbt, hge_off⟩ := hall_in
          let off0 := (loc n hn (ib.val + (n - rb) + (n - istar.val))).val
          have hoff0_ge : w + 1 ≤ off0 := hge_off
          have hoff0_lt : off0 < n := Nat.mod_lt _ hn
          let r0 := n - off0
          have hr0_1 : 1 ≤ r0 := by omega
          have hr0_h : r0 ≤ h := by omega
          have hcong : (ib.val + (n - rb) + (n - istar.val)) % n = n - r0 := by
            dsimp only [off0, r0, loc] at *; omega
          by_cases hcmp : r0 < rb
          · let d := rb - r0
            have hd1 : 1 ≤ d := by omega
            have hdt : d ≤ t := by omega
            have hist_eq : istar = loc n hn (ib.val + (n - d)) := by
              apply Fin.ext
              have hmod : (ib.val + (n - d) + (n - istar.val)) % n = 0 := by
                have hstep : ((ib.val + (n - rb) + (n - istar.val)) + r0) % n = ((n - r0) + r0) % n := by
                  calc ((ib.val + (n - rb) + (n - istar.val)) + r0) % n
                      = ((ib.val + (n - rb) + (n - istar.val)) % n + r0 % n) % n := Nat.add_mod _ _ _
                    _ = ((n - r0) % n + r0 % n) % n := by rw [hcong]; conv_rhs => rw [Nat.mod_eq_of_lt (show n - r0 < n by omega)]
                    _ = ((n - r0) + r0) % n := (Nat.add_mod _ _ _).symm
                have hl : ib.val + (n - rb) + (n - istar.val) + r0 = ib.val + (n - d) + (n - istar.val) := by omega
                have hr : n - r0 + r0 = n := by omega
                rw [hl, hr, Nat.mod_self] at hstep; exact hstep
              have hsum : (ib.val + (n - d)) % n = istar.val := by
                have hlt_m : (ib.val + (n - d)) % n < n := Nat.mod_lt _ hn
                by_cases hle : istar.val ≤ (ib.val + (n - d)) % n
                · have h1 : (ib.val + (n - d)) % n + (n - istar.val) = ((ib.val + (n - d)) % n - istar.val) + n := by omega
                  have h2 : ((ib.val + (n - d)) % n + (n - istar.val)) % n = 0 := by
                    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]; exact hmod
                  rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at h2; omega
                · have h2 : ((ib.val + (n - d)) % n + (n - istar.val)) % n = 0 := by
                    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]; exact hmod
                  rw [Nat.mod_eq_of_lt (by omega)] at h2; omega
              exact hsum.symm
            have hb_f : b.val istar = false := by rw [hist_eq]; exact hb_zero d hd1 hdt
            have hy_a : y istar = astar.val istar := hin_jstar istar (Or.inl histar_lt)
            have hy_b : y istar = b.val istar := by
              have h0 := hin_istar 0 (by omega)
              have hf : loc n hn (istar.val + 0) = istar := Fin.ext (by dsimp [loc]; rw [Nat.mod_eq_of_lt istar.isLt])
              rw [hf] at h0; exact h0
            rw [hy_a, ha_val0] at hy_b
            rw [hb_f] at hy_b
            exact Bool.noConfusion hy_b
          · by_cases heq_r : rb = r0
            · have hmod : (ib.val + (n - istar.val)) % n = 0 := by
                have hstep : ((ib.val + (n - rb) + (n - istar.val)) + rb) % n = ((n - r0) + rb) % n := by
                  calc ((ib.val + (n - rb) + (n - istar.val)) + rb) % n
                      = ((ib.val + (n - rb) + (n - istar.val)) % n + rb % n) % n := Nat.add_mod _ _ _
                    _ = ((n - r0) % n + rb % n) % n := by rw [hcong]; conv_rhs => rw [Nat.mod_eq_of_lt (show n - r0 < n by omega)]
                    _ = ((n - r0) + rb) % n := (Nat.add_mod _ _ _).symm
                have hl : ib.val + (n - rb) + (n - istar.val) + rb = ib.val + (n - istar.val) + n := by omega
                have hr : n - r0 + rb = n := by omega
                rw [hl, hr, Nat.add_mod_right, Nat.mod_self] at hstep; exact hstep
              have hij : ib.val = istar.val := by
                by_cases hle : istar.val ≤ ib.val
                · have h1 : ib.val + (n - istar.val) = (ib.val - istar.val) + n := by omega
                  rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hmod; omega
                · rw [Nat.mod_eq_of_lt (by omega)] at hmod; omega
              exact hne (Fin.ext hij)
            · let q := r0 - rb
              have hq1 : 1 ≤ q := by omega
              have hqh : q < h := by omega
              let d := t + 1 - q
              have hd1 : 1 ≤ d := by omega
              have hdt : d ≤ t := by omega
              let pstar := loc n hn (istar.val + (n - t - 1))
              have hp_eq : pstar = loc n hn (ib.val + (n - d)) := by
                apply Fin.ext
                change (istar.val + (n - t - 1)) % n = (ib.val + (n - d)) % n
                have hstep : ((ib.val + (n - rb) + (n - istar.val)) + (istar.val + (n - t - 1))) % n =
                    ((n - r0) + (istar.val + (n - t - 1))) % n := by
                  calc ((ib.val + (n - rb) + (n - istar.val)) + (istar.val + (n - t - 1))) % n
                      = ((ib.val + (n - rb) + (n - istar.val)) % n + (istar.val + (n - t - 1)) % n) % n := Nat.add_mod _ _ _
                    _ = ((n - r0) % n + (istar.val + (n - t - 1)) % n) % n := by rw [hcong]; conv_rhs => rw [Nat.mod_eq_of_lt (show n - r0 < n by omega)]
                    _ = ((n - r0) + (istar.val + (n - t - 1))) % n := (Nat.add_mod _ _ _).symm
                have hl : ib.val + (n - rb) + (n - istar.val) + (istar.val + (n - t - 1)) =
                    (ib.val + (n - d) + (n - r0)) + n := by omega
                rw [hl, Nat.add_mod_right] at hstep
                have hadd_cancel : ∀ A B C : ℕ, (A + C) % n = (B + C) % n → A % n = B % n := by
                  intro A B C hAB
                  have h1 : (A + C + (n - C % n)) % n = (B + C + (n - C % n)) % n := by
                    rw [Nat.add_mod (A + C), hAB, ← Nat.add_mod (B + C)]
                  have hC : C + (n - C % n) = n * (C / n + 1) := by
                    have hdiv := (Nat.div_add_mod C n).symm
                    have hlt := Nat.mod_lt C hn
                    rw [Nat.mul_add, Nat.mul_one]; omega
                  have hA : A + C + (n - C % n) = A + n * (C / n + 1) := by omega
                  have hB : B + C + (n - C % n) = B + n * (C / n + 1) := by omega
                  rw [hA, hB, Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left] at h1
                  exact h1
                have hsw : n - r0 + (istar.val + (n - t - 1)) = (istar.val + (n - t - 1)) + (n - r0) := by ring
                rw [hsw] at hstep
                exact (hadd_cancel _ _ (n - r0) hstep).symm
              have hb_f : b.val pstar = false := by rw [hp_eq]; exact hb_zero d hd1 hdt
              have hy_a : y pstar = astar.val pstar := by
                have hps : pstar = loc n hn (istar.val + (n - (t + 1))) := rfl
                rw [hps]; exact hin_jstar _ (hsite_in_jstar istar histar_lt (t + 1) le_rfl)
              have hy_b : y pstar = b.val pstar := hin_istar (n - t - 1) (by omega)
              rw [hy_a, ha_flank] at hy_b
              rw [hb_f] at hy_b
              exact Bool.noConfusion hy_b
      have hy_eq_b : y = b.val := by
        funext x
        let off := (loc n hn (x.val + (n - istar.val))).val
        have hloc : loc n hn (istar.val + off) = x := by
          apply Fin.ext
          change (istar.val + (x.val + (n - istar.val)) % n) % n = x.val
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          have hsum : istar.val + (x.val + (n - istar.val)) = x.val + n := by omega
          rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt x.isLt]
        by_cases hoff : off < w + 1
        · have hyb := hin_istar off hoff
          rw [hloc] at hyb; exact hyb
        · let r := n - off
          have hr1 : 1 ≤ r := by have := Nat.mod_lt (x.val + (n - istar.val)) hn; omega
          have hrh : r ≤ h := by omega
          have hrt : r ≤ t := by omega
          have hx_eq : x = loc n hn (istar.val + (n - r)) := by
            rw [← hloc]; congr 1; omega
          have hya := hin_jstar x (by rw [hx_eq]; exact hsite_in_jstar istar histar_lt r (by omega))
          rw [hya, hx_eq, ha_zero r hr1 hrt, ← hib_eq, hb_zero r hr1 hrt]
      let kb : Fin M := ePool.symm b
      have hcode_kb : code kb = y := by
        dsimp only [code, kb]; rw [ePool.apply_symm_apply, hy_eq_b]
      have hport_kb : port kb = (istar, win n w hn y istar) := by
        dsimp only [port, kb, code]
        have hob : owner b = istar := hib_eq
        rw [ePool.apply_symm_apply, hy_eq_b, hob]
      rcases hall istar with hbase | ⟨k', hk', hpk'⟩
      · exfalso
        rw [← hport_kb] at hbase
        simp only [base, decide_eq_true_eq] at hbase
        exact hbase.2 kb rfl
      · have hkeq : k' = kb := hport_inj (hpk'.trans hport_kb.symm)
        rw [hkeq] at hk'
        exact ⟨kb, hk', hcode_kb⟩
    · rintro ⟨k, hk, rfl⟩ j
      by_cases hj : j = owner (ePool k)
      · right
        rw [hj]
        exact ⟨k, hk, rfl⟩
      · left
        simp only [base, decide_eq_true_eq]
        refine ⟨⟨code k, (ePool k).property, rfl⟩, fun k' hpk' => ?_⟩
        have h1 : owner (ePool k') = j := (Prod.ext_iff.mp hpk').1
        have h2 : win n w hn (code k') (owner (ePool k')) = win n w hn (code k) j := (Prod.ext_iff.mp hpk').2
        rw [← h1] at h2
        have heq := huniq_pool (ePool k') (ePool k) h2
        rw [heq] at h1
        exact hj h1.symm

end aux.C826

theorem aux.C826 :
∀ (n w : Nat) (hn : 0 < n), 0 < w →
  let D := 2^w
  let J := 2^(min n (w+1))
  let K := min (2^n) (n*D)
  let Word := Fin n → Bool
  let Slot := Fin n × (Fin (w+1) → Bool)
  let loc := fun k : Nat => (⟨k % n, Nat.mod_lt _ hn⟩ : Fin n)
  let solutions := fun (tab : Slot → Bool) => (Finset.univ : Finset Word).filter
    (fun x => ∀ i : Fin n, tab (i,fun j => x (loc (i.val+j.val))) = true)
  ∃ (M : Nat) (base : Slot → Bool) (port : Fin M → Slot)
      (code : Fin M → Word) (fixed : Finset Word),
    J ≤ M ∧ K ≤ 64*M ∧ (n-w)*D ≤ 2*M ∧ Function.Injective port ∧
    Function.Injective code ∧ (∀ i, base (port i) = false ∧ code i ∉ fixed) ∧
    (fixed.card = 0 ∨ fixed.card = D) ∧ (n ≤ w+1 → M = 2^n ∧ fixed = ∅) ∧
    ∀ enabled : Finset (Fin M), solutions (fun slot =>
      base slot || decide (slot ∈ enabled.image port)) = fixed ∪ enabled.image code := by
  intro n w hn hw D J K Word Slot loc solutions
  by_cases h1 : n ≤ w + 1
  · exact PEqualNP.Outside.L_clb_118.aux.C826.case_small_n n w hn hw h1
  · by_cases h2 : n ≤ w + 3
    · exact PEqualNP.Outside.L_clb_118.aux.C826.case_mid_small n w hn hw (by omega) h2
    · by_cases h3 : n - w ≤ 8 ∨ n ≤ 32 * (n - w)
      · exact PEqualNP.Outside.L_clb_118.aux.C826.case_parity_flip n w hn hw (by omega) h3
      · push Not at h3
        exact PEqualNP.Outside.L_clb_118.aux.C826.case_large_dense n w hn hw (by omega) h3.2

namespace aux.C045

open PEqualNP.CircuitLowerBounds

private theorem testBit_false_of_ge {a k j : Nat} (ha : a < 2 ^ k) (hj : k ≤ j) :
    a.testBit j = false := by
  have hpow : 2 ^ k ≤ 2 ^ j := Nat.pow_le_pow_right (by omega) hj
  have hlt : a < 2 ^ j := Nat.lt_of_lt_of_le ha hpow
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.div_eq_of_lt hlt]
  rfl

private theorem testBit_one_shiftLeft (p j : Nat) :
    (1 <<< p).testBit j = decide (j = p) := by
  rw [Nat.testBit_shiftLeft]
  by_cases hle : p ≤ j
  · simp only [decide_eq_true hle, Bool.true_and]
    by_cases heq : j = p
    · subst heq; simp
    · simp only [decide_eq_false heq]
      exact testBit_false_of_ge (k := 1) (by omega) (by omega)
  · have hne : j ≠ p := by omega
    simp [hle, hne]

private theorem testBit_bool_shiftLeft (b : Bool) (p j : Nat) :
    (b.toNat <<< p).testBit j = (decide (j = p) && b) := by
  cases b
  · simp
  · simp only [Bool.toNat_true, Bool.and_true]
    exact testBit_one_shiftLeft p j

private def packBits (len : Nat) (f : Nat → Bool) : Nat :=
  (List.range len).foldl (fun acc j => acc ||| ((f j).toNat <<< j)) 0

private theorem packBits_testBit (len : Nat) (f : Nat → Bool) (j : Nat) :
    (packBits len f).testBit j = if j < len then f j else false := by
  induction len with
  | zero => simp [packBits]
  | succ len ih =>
    unfold packBits at ih ⊢
    rw [List.range_succ, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil]
    rw [Nat.testBit_or, ih, testBit_bool_shiftLeft]
    by_cases hlt : j < len
    · have hne : j ≠ len := by omega
      have hlt2 : j < len + 1 := by omega
      simp [hlt, hne, hlt2]
    · by_cases heq : j = len
      · subst heq; simp
      · have hlt2 : ¬ j < len + 1 := by omega
        simp [hlt, heq, hlt2]

private theorem packBits_lt (len : Nat) (f : Nat → Bool) : packBits len f < 2 ^ len := by
  have hmod : packBits len f % 2 ^ len < 2 ^ len := Nat.mod_lt _ (Nat.two_pow_pos len)
  suffices heq : packBits len f = packBits len f % 2 ^ len by omega
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_mod_two_pow, packBits_testBit]
  by_cases h : j < len <;> simp [h]

private theorem testBit_two_mul_add_bool (h : Nat) (c : Bool) (r : Nat) :
    (2 * h + c.toNat).testBit r = if r = 0 then c else h.testBit (r - 1) := by
  cases r with
  | zero =>
    rw [Nat.testBit_zero]
    cases c <;> simp
  | succ r =>
    simp only [Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
    rw [Nat.testBit_succ]
    have hdiv : (2 * h + c.toNat) / 2 = h := by cases c <;> (simp only [Bool.toNat_false, Bool.toNat_true]; omega)
    rw [hdiv]

private theorem testBit_add_bool_mul_pow {z t : Nat} (hz : z < 2 ^ t) (b : Bool) (j : Nat) :
    (z + b.toNat * 2 ^ t).testBit j =
      if j < t then z.testBit j else if j = t then b else false := by
  by_cases hlt : j < t
  · simp only [hlt, ↓reduceIte]
    rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
    have hpow : 2 ^ t = 2 ^ j * (2 * 2 ^ (t - j - 1)) := by
      rw [← Nat.pow_succ', ← Nat.pow_add]; congr 1; omega
    rw [hpow, ← mul_assoc, mul_comm b.toNat (2 ^ j), mul_assoc,
        Nat.add_mul_div_left _ _ (Nat.two_pow_pos j)]
    have hmod : (z / 2 ^ j + b.toNat * (2 * 2 ^ (t - j - 1))) % 2 = (z / 2 ^ j) % 2 := by
      have : b.toNat * (2 * 2 ^ (t - j - 1)) = 2 * (b.toNat * 2 ^ (t - j - 1)) := by ring
      rw [this, Nat.add_mul_mod_self_left]
    rw [hmod]
  · simp only [hlt, ↓reduceIte]
    by_cases heq : j = t
    · subst heq
      simp only [↓reduceIte]
      rw [Nat.testBit_eq_decide_div_mod_eq, mul_comm b.toNat (2 ^ j),
          Nat.add_mul_div_left _ _ (Nat.two_pow_pos j), Nat.div_eq_of_lt hz, Nat.zero_add]
      cases b <;> rfl
    · simp only [heq, ↓reduceIte]
      apply testBit_false_of_ge (k := t + 1) _ (by omega)
      have hb : b.toNat ≤ 1 := by cases b <;> simp
      have : 2 ^ (t + 1) = 2 ^ t + 2 ^ t := by rw [Nat.pow_succ]; omega
      nlinarith

private def stepWire (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

private def evalW (x : List Bool) (gs : List Gate) : List Bool :=
  gs.foldl stepWire x

private def wireVal (x : List Bool) (gs : List Gate) (idx : Nat) : Bool :=
  (evalW x gs).getD idx false

private def GoodGates (inputs : Nat) (gs : List Gate) : Prop :=
  (∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2) ∧
  (∀ j < gs.length, ∀ i ∈ (gs.getD j ⟨GateOp.or, []⟩).inputs, i < inputs + j)

private def Extends (gs gs' : List Gate) : Prop :=
  ∃ ext, gs' = gs ++ ext

private theorem Extends_refl (gs : List Gate) : Extends gs gs :=
  ⟨[], by simp⟩

private theorem Extends_trans {a b c : List Gate} (h1 : Extends a b) (h2 : Extends b c) :
    Extends a c := by
  rcases h1 with ⟨e1, rfl⟩
  rcases h2 with ⟨e2, rfl⟩
  exact ⟨e1 ++ e2, by simp [List.append_assoc]⟩

private theorem Extends_len {a b : List Gate} (h : Extends a b) : a.length ≤ b.length := by
  rcases h with ⟨e, rfl⟩
  simp

private theorem evalW_len (x : List Bool) (gs : List Gate) :
    (evalW x gs).length = x.length + gs.length := by
  unfold evalW
  induction gs generalizing x with
  | nil => simp
  | cons g tl ih =>
    simp only [List.foldl_cons, List.length_cons]
    rw [ih (stepWire x g)]
    simp [stepWire]
    omega

private theorem evalW_append (x : List Bool) (gs1 gs2 : List Gate) :
    evalW x (gs1 ++ gs2) = evalW (evalW x gs1) gs2 := by
  unfold evalW
  rw [List.foldl_append]

private theorem stepWire_getD_lt (w : List Bool) (g : Gate) {i : Nat} (hi : i < w.length) :
    (stepWire w g).getD i false = w.getD i false := by
  simp [stepWire, List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

private theorem stepWire_getD_self (w : List Bool) (g : Gate) :
    (stepWire w g).getD w.length false = g.op.eval (g.inputs.map fun i => w.getD i false) := by
  simp [stepWire, List.getD_eq_getElem?_getD]

private theorem wireVal_extends {x : List Bool} {gs1 gs2 : List Gate} {idx : Nat}
    (hext : Extends gs1 gs2) (hidx : idx < x.length + gs1.length) :
    wireVal x gs2 idx = wireVal x gs1 idx := by
  rcases hext with ⟨ext, rfl⟩
  unfold wireVal
  rw [evalW_append]
  have hlen : idx < (evalW x gs1).length := by rw [evalW_len]; exact hidx
  generalize evalW x gs1 = w at hlen ⊢
  unfold evalW
  induction ext generalizing w with
  | nil => rfl
  | cons g tl ih =>
    simp only [List.foldl_cons]
    have hlen' : idx < (stepWire w g).length := by simp [stepWire]; omega
    rw [ih (stepWire w g) hlen', stepWire_getD_lt w g hlen]

private theorem wireVal_snoc_self (x : List Bool) (gs : List Gate) (g : Gate) :
    wireVal x (gs ++ [g]) (x.length + gs.length) =
      g.op.eval (g.inputs.map (wireVal x gs)) := by
  unfold wireVal
  rw [evalW_append]
  unfold evalW
  simp only [List.foldl_cons, List.foldl_nil]
  have hlen : x.length + gs.length = (gs.foldl stepWire x).length := (evalW_len x gs).symm
  rw [hlen, stepWire_getD_self]

private theorem GoodGates_nil (inputs : Nat) : GoodGates inputs [] :=
  ⟨fun _ h => (by cases h), fun _ h => (by simp at h)⟩

private theorem GoodGates_snoc {inputs : Nat} {gs : List Gate} {g : Gate}
    (hg : GoodGates inputs gs)
    (hop : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp))
    (hlen : g.inputs.length ≤ 2)
    (hback : ∀ i ∈ g.inputs, i < inputs + gs.length) :
    GoodGates inputs (gs ++ [g]) := by
  refine ⟨?_, ?_⟩
  · intro g' hg'
    rcases List.mem_append.mp hg' with h1 | h2
    · exact hg.1 g' h1
    · rw [List.mem_singleton.mp h2]
      exact ⟨hop, hlen⟩
  · intro j hj i hi
    simp only [List.length_append, List.length_singleton] at hj
    by_cases hlt : j < gs.length
    · have hget : (gs ++ [g]).getD j ⟨GateOp.or, []⟩ = gs.getD j ⟨GateOp.or, []⟩ := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt]
      rw [hget] at hi
      exact hg.2 j hlt i hi
    · have heq : j = gs.length := by omega
      subst heq
      have hget : (gs ++ [g]).getD gs.length ⟨GateOp.or, []⟩ = g := by
        simp [List.getD_eq_getElem?_getD]
      rw [hget] at hi
      exact hback i hi

private def addFalse (inputs : Nat) (gs : List Gate) : List Gate × Nat :=
  (gs ++ [⟨.or, []⟩], inputs + gs.length)

private def addTrue (inputs : Nat) (gs : List Gate) : List Gate × Nat :=
  (gs ++ [⟨.and, []⟩], inputs + gs.length)

private def addAnd (inputs : Nat) (gs : List Gate) (a b : Nat) : List Gate × Nat :=
  (gs ++ [⟨.and, [a, b]⟩], inputs + gs.length)

private def addOr (inputs : Nat) (gs : List Gate) (a b : Nat) : List Gate × Nat :=
  (gs ++ [⟨.or, [a, b]⟩], inputs + gs.length)

private def addNot (inputs : Nat) (gs : List Gate) (a : Nat) : List Gate × Nat :=
  (gs ++ [⟨.not, [a]⟩], inputs + gs.length)

private theorem addFalse_spec {inputs : Nat} {gs : List Gate} (hg : GoodGates inputs gs) :
    let r := addFalse inputs gs
    Extends gs r.1 ∧ r.1.length = gs.length + 1 ∧ GoodGates inputs r.1 ∧ r.2 < inputs + r.1.length ∧
    ∀ x : List Bool, x.length = inputs → wireVal x r.1 r.2 = false := by
  refine ⟨⟨[⟨.or, []⟩], rfl⟩, by simp [addFalse],
    GoodGates_snoc hg (by simp) (by simp) (fun _ h => by simp at h),
    by simp [addFalse], ?_⟩
  intro x hx
  dsimp only [addFalse]
  rw [← hx, wireVal_snoc_self]
  rfl

private theorem addTrue_spec {inputs : Nat} {gs : List Gate} (hg : GoodGates inputs gs) :
    let r := addTrue inputs gs
    Extends gs r.1 ∧ r.1.length = gs.length + 1 ∧ GoodGates inputs r.1 ∧ r.2 < inputs + r.1.length ∧
    ∀ x : List Bool, x.length = inputs → wireVal x r.1 r.2 = true := by
  refine ⟨⟨[⟨.and, []⟩], rfl⟩, by simp [addTrue],
    GoodGates_snoc hg (by simp) (by simp) (fun _ h => by simp at h),
    by simp [addTrue], ?_⟩
  intro x hx
  dsimp only [addTrue]
  rw [← hx, wireVal_snoc_self]
  rfl

private theorem addAnd_spec {inputs : Nat} {gs : List Gate} {a b : Nat}
    (hg : GoodGates inputs gs) (ha : a < inputs + gs.length) (hb : b < inputs + gs.length) :
    let r := addAnd inputs gs a b
    Extends gs r.1 ∧ r.1.length = gs.length + 1 ∧ GoodGates inputs r.1 ∧ r.2 < inputs + r.1.length ∧
    ∀ x : List Bool, x.length = inputs →
      wireVal x r.1 r.2 = (wireVal x gs a && wireVal x gs b) := by
  refine ⟨⟨[⟨.and, [a, b]⟩], rfl⟩, by simp [addAnd],
    GoodGates_snoc hg (by simp) (by simp) (fun i hi => by simp at hi; rcases hi with rfl | rfl <;> omega),
    by simp [addAnd], ?_⟩
  intro x hx
  dsimp only [addAnd]
  rw [← hx, wireVal_snoc_self]
  simp [GateOp.eval]

private theorem addOr_spec {inputs : Nat} {gs : List Gate} {a b : Nat}
    (hg : GoodGates inputs gs) (ha : a < inputs + gs.length) (hb : b < inputs + gs.length) :
    let r := addOr inputs gs a b
    Extends gs r.1 ∧ r.1.length = gs.length + 1 ∧ GoodGates inputs r.1 ∧ r.2 < inputs + r.1.length ∧
    ∀ x : List Bool, x.length = inputs →
      wireVal x r.1 r.2 = (wireVal x gs a || wireVal x gs b) := by
  refine ⟨⟨[⟨.or, [a, b]⟩], rfl⟩, by simp [addOr],
    GoodGates_snoc hg (by simp) (by simp) (fun i hi => by simp at hi; rcases hi with rfl | rfl <;> omega),
    by simp [addOr], ?_⟩
  intro x hx
  dsimp only [addOr]
  rw [← hx, wireVal_snoc_self]
  simp [GateOp.eval]

private theorem addNot_spec {inputs : Nat} {gs : List Gate} {a : Nat}
    (hg : GoodGates inputs gs) (ha : a < inputs + gs.length) :
    let r := addNot inputs gs a
    Extends gs r.1 ∧ r.1.length = gs.length + 1 ∧ GoodGates inputs r.1 ∧ r.2 < inputs + r.1.length ∧
    ∀ x : List Bool, x.length = inputs →
      wireVal x r.1 r.2 = !(wireVal x gs a) := by
  refine ⟨⟨[⟨.not, [a]⟩], rfl⟩, by simp [addNot],
    GoodGates_snoc hg (by simp) (by simp) (fun i hi => by simp at hi; subst hi; exact ha),
    by simp [addNot], ?_⟩
  intro x hx
  dsimp only [addNot]
  rw [← hx, wireVal_snoc_self]
  simp [GateOp.eval]

private def addFullAdder (inputs : Nat) (gs : List Gate) (a b cin : Nat) :
    List Gate × Nat × Nat :=
  let p := inputs + gs.length
  let g1 := gs ++ [⟨.or, [a, b]⟩]
  let g2 := g1 ++ [⟨.and, [a, b]⟩]
  let g3 := g2 ++ [⟨.not, [p + 1]⟩]
  let g4 := g3 ++ [⟨.and, [p, p + 2]⟩]
  let g5 := g4 ++ [⟨.or, [p + 3, cin]⟩]
  let g6 := g5 ++ [⟨.and, [p + 3, cin]⟩]
  let g7 := g6 ++ [⟨.not, [p + 5]⟩]
  let g8 := g7 ++ [⟨.and, [p + 4, p + 6]⟩]
  let g9 := g8 ++ [⟨.or, [p + 1, p + 5]⟩]
  (g9, p + 7, p + 8)

private theorem fullAdder_bool (a b c : Bool) :
    let s1 := (a || b) && !(a && b)
    let sum := (s1 || c) && !(s1 && c)
    let cout := (a && b) || (s1 && c)
    a.toNat + b.toNat + c.toNat = sum.toNat + 2 * cout.toNat := by
  cases a <;> cases b <;> cases c <;> rfl

private theorem addFullAdder_spec {inputs : Nat} {gs : List Gate} {a b cin : Nat}
    (hg : GoodGates inputs gs)
    (ha : a < inputs + gs.length) (hb : b < inputs + gs.length) (hc : cin < inputs + gs.length) :
    let r := addFullAdder inputs gs a b cin
    Extends gs r.1 ∧ r.1.length = gs.length + 9 ∧ GoodGates inputs r.1 ∧
    r.2.1 < inputs + r.1.length ∧ r.2.2 < inputs + r.1.length ∧
    ∀ x : List Bool, x.length = inputs →
      (wireVal x gs a).toNat + (wireVal x gs b).toNat + (wireVal x gs cin).toNat =
        (wireVal x r.1 r.2.1).toNat + 2 * (wireVal x r.1 r.2.2).toNat := by
  unfold addFullAdder
  set p := inputs + gs.length
  set g1 := gs ++ [⟨.or, [a, b]⟩]
  set g2 := g1 ++ [⟨.and, [a, b]⟩]
  set g3 := g2 ++ [⟨.not, [p + 1]⟩]
  set g4 := g3 ++ [⟨.and, [p, p + 2]⟩]
  set g5 := g4 ++ [⟨.or, [p + 3, cin]⟩]
  set g6 := g5 ++ [⟨.and, [p + 3, cin]⟩]
  set g7 := g6 ++ [⟨.not, [p + 5]⟩]
  set g8 := g7 ++ [⟨.and, [p + 4, p + 6]⟩]
  set g9 := g8 ++ [⟨.or, [p + 1, p + 5]⟩]
  have hl1 : g1.length = gs.length + 1 := by simp [g1]
  have hl2 : g2.length = gs.length + 2 := by simp [g2, hl1]
  have hl3 : g3.length = gs.length + 3 := by simp [g3, hl2]
  have hl4 : g4.length = gs.length + 4 := by simp [g4, hl3]
  have hl5 : g5.length = gs.length + 5 := by simp [g5, hl4]
  have hl6 : g6.length = gs.length + 6 := by simp [g6, hl5]
  have hl7 : g7.length = gs.length + 7 := by simp [g7, hl6]
  have hl8 : g8.length = gs.length + 8 := by simp [g8, hl7]
  have hl9 : g9.length = gs.length + 9 := by simp [g9, hl8]
  have he1 : Extends gs g1 := ⟨_, rfl⟩
  have he2 : Extends g1 g2 := ⟨_, rfl⟩
  have he3 : Extends g2 g3 := ⟨_, rfl⟩
  have he4 : Extends g3 g4 := ⟨_, rfl⟩
  have he5 : Extends g4 g5 := ⟨_, rfl⟩
  have he6 : Extends g5 g6 := ⟨_, rfl⟩
  have he7 : Extends g6 g7 := ⟨_, rfl⟩
  have he8 : Extends g7 g8 := ⟨_, rfl⟩
  have he9 : Extends g8 g9 := ⟨_, rfl⟩
  have hg1 : GoodGates inputs g1 := GoodGates_snoc hg (by simp) (by simp) (by intro i hi; simp at hi; rcases hi with rfl | rfl <;> omega)
  have hg2 : GoodGates inputs g2 := GoodGates_snoc hg1 (by simp) (by simp) (by intro i hi; simp at hi; rcases hi with rfl | rfl <;> omega)
  have hg3 : GoodGates inputs g3 := GoodGates_snoc hg2 (by simp) (by simp) (by intro i hi; simp at hi; subst hi; omega)
  have hg4 : GoodGates inputs g4 := GoodGates_snoc hg3 (by simp) (by simp) (by intro i hi; simp at hi; rcases hi with rfl | rfl <;> omega)
  have hg5 : GoodGates inputs g5 := GoodGates_snoc hg4 (by simp) (by simp) (by intro i hi; simp at hi; rcases hi with rfl | rfl <;> omega)
  have hg6 : GoodGates inputs g6 := GoodGates_snoc hg5 (by simp) (by simp) (by intro i hi; simp at hi; rcases hi with rfl | rfl <;> omega)
  have hg7 : GoodGates inputs g7 := GoodGates_snoc hg6 (by simp) (by simp) (by intro i hi; simp at hi; subst hi; omega)
  have hg8 : GoodGates inputs g8 := GoodGates_snoc hg7 (by simp) (by simp) (by intro i hi; simp at hi; rcases hi with rfl | rfl <;> omega)
  have hg9 : GoodGates inputs g9 := GoodGates_snoc hg8 (by simp) (by simp) (by intro i hi; simp at hi; rcases hi with rfl | rfl <;> omega)
  refine ⟨Extends_trans he1 (Extends_trans he2 (Extends_trans he3 (Extends_trans he4
    (Extends_trans he5 (Extends_trans he6 (Extends_trans he7 (Extends_trans he8 he9))))))),
    hl9, hg9, by change p + 7 < inputs + g9.length; omega, by change p + 8 < inputs + g9.length; omega, ?_⟩
  intro x hx
  set va := wireVal x gs a
  set vb := wireVal x gs b
  set vc := wireVal x gs cin
  have hp : x.length + gs.length = p := by omega
  have w0 : wireVal x g1 p = (va || vb) := by
    rw [← hp]; change wireVal x (gs ++ [⟨.or, [a, b]⟩]) (x.length + gs.length) = _
    rw [wireVal_snoc_self]; simp [GateOp.eval, va, vb]
  have w1 : wireVal x g2 (p + 1) = (va && vb) := by
    have hq : x.length + g1.length = p + 1 := by omega
    rw [← hq]; change wireVal x (g1 ++ [⟨.and, [a, b]⟩]) (x.length + g1.length) = _
    rw [wireVal_snoc_self]
    simp only [List.map_cons, List.map_nil, GateOp.eval, List.all_cons, List.all_nil, id_eq, Bool.and_true]
    rw [wireVal_extends he1 (by omega), wireVal_extends he1 (by omega)]
  have w2 : wireVal x g3 (p + 2) = !(va && vb) := by
    have hq : x.length + g2.length = p + 2 := by omega
    rw [← hq]; change wireVal x (g2 ++ [⟨.not, [p + 1]⟩]) (x.length + g2.length) = _
    rw [wireVal_snoc_self]; simp [GateOp.eval, w1]
  have w3 : wireVal x g4 (p + 3) = ((va || vb) && !(va && vb)) := by
    have hq : x.length + g3.length = p + 3 := by omega
    rw [← hq]; change wireVal x (g3 ++ [⟨.and, [p, p + 2]⟩]) (x.length + g3.length) = _
    rw [wireVal_snoc_self]
    simp only [List.map_cons, List.map_nil, GateOp.eval, List.all_cons, List.all_nil, id_eq, Bool.and_true]
    rw [wireVal_extends (Extends_trans he2 he3) (by omega), w0, w2]
  have w4 : wireVal x g5 (p + 4) = (((va || vb) && !(va && vb)) || vc) := by
    have hq : x.length + g4.length = p + 4 := by omega
    rw [← hq]; change wireVal x (g4 ++ [⟨.or, [p + 3, cin]⟩]) (x.length + g4.length) = _
    rw [wireVal_snoc_self]
    simp only [List.map_cons, List.map_nil, GateOp.eval, List.any_cons, List.any_nil, id_eq, Bool.or_false]
    rw [w3, wireVal_extends (Extends_trans he1 (Extends_trans he2 (Extends_trans he3 he4))) (by omega)]
  have w5 : wireVal x g6 (p + 5) = (((va || vb) && !(va && vb)) && vc) := by
    have hq : x.length + g5.length = p + 5 := by omega
    rw [← hq]; change wireVal x (g5 ++ [⟨.and, [p + 3, cin]⟩]) (x.length + g5.length) = _
    rw [wireVal_snoc_self]
    simp only [List.map_cons, List.map_nil, GateOp.eval, List.all_cons, List.all_nil, id_eq, Bool.and_true]
    rw [wireVal_extends he5 (by omega), w3,
        wireVal_extends (Extends_trans he1 (Extends_trans he2 (Extends_trans he3 (Extends_trans he4 he5)))) (by omega)]
  have w6 : wireVal x g7 (p + 6) = !(((va || vb) && !(va && vb)) && vc) := by
    have hq : x.length + g6.length = p + 6 := by omega
    rw [← hq]; change wireVal x (g6 ++ [⟨.not, [p + 5]⟩]) (x.length + g6.length) = _
    rw [wireVal_snoc_self]; simp [GateOp.eval, w5]
  have w7 : wireVal x g8 (p + 7) =
      ((((va || vb) && !(va && vb)) || vc) && !(((va || vb) && !(va && vb)) && vc)) := by
    have hq : x.length + g7.length = p + 7 := by omega
    rw [← hq]; change wireVal x (g7 ++ [⟨.and, [p + 4, p + 6]⟩]) (x.length + g7.length) = _
    rw [wireVal_snoc_self]
    simp only [List.map_cons, List.map_nil, GateOp.eval, List.all_cons, List.all_nil, id_eq, Bool.and_true]
    rw [wireVal_extends (Extends_trans he6 he7) (by omega), w4, w6]
  have w8 : wireVal x g9 (p + 8) = ((va && vb) || (((va || vb) && !(va && vb)) && vc)) := by
    have hq : x.length + g8.length = p + 8 := by omega
    rw [← hq]; change wireVal x (g8 ++ [⟨.or, [p + 1, p + 5]⟩]) (x.length + g8.length) = _
    rw [wireVal_snoc_self]
    simp only [List.map_cons, List.map_nil, GateOp.eval, List.any_cons, List.any_nil, id_eq, Bool.or_false]
    rw [wireVal_extends (Extends_trans he3 (Extends_trans he4 (Extends_trans he5 (Extends_trans he6 (Extends_trans he7 he8))))) (by omega),
        w1, wireVal_extends (Extends_trans he7 he8) (by omega), w5]
  have w7' : wireVal x g9 (p + 7) =
      ((((va || vb) && !(va && vb)) || vc) && !(((va || vb) && !(va && vb)) && vc)) := by
    rw [wireVal_extends he9 (by omega), w7]
  rw [w7', w8]
  exact fullAdder_bool va vb vc

private def decodeNum (x : List Bool) (gs : List Gate) : List Nat → Nat
  | [] => 0
  | w :: ws => (wireVal x gs w).toNat + 2 * decodeNum x gs ws

private theorem decodeNum_extends {x : List Bool} {gs1 gs2 : List Gate} {ws : List Nat}
    (hext : Extends gs1 gs2) (hws : ∀ w ∈ ws, w < x.length + gs1.length) :
    decodeNum x gs2 ws = decodeNum x gs1 ws := by
  induction ws with
  | nil => rfl
  | cons w tl ih =>
    simp only [decodeNum]
    rw [wireVal_extends hext (hws w (List.mem_cons_self ..)),
        ih (fun u hu => hws u (List.mem_cons_of_mem _ hu))]

private theorem decodeNum_testBit (x : List Bool) (gs : List Gate) (ws : List Nat) (b : Nat) :
    (decodeNum x gs ws).testBit b = if b < ws.length then wireVal x gs (ws.getD b 0) else false := by
  induction ws generalizing b with
  | nil => simp [decodeNum]
  | cons w tl ih =>
    simp only [decodeNum, List.length_cons]
    have hcomm : (wireVal x gs w).toNat + 2 * decodeNum x gs tl =
        2 * decodeNum x gs tl + (wireVal x gs w).toNat := by omega
    rw [hcomm, testBit_two_mul_add_bool]
    cases b with
    | zero => simp
    | succ b =>
      simp only [Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
      rw [ih b]
      have hiff : (b + 1 < tl.length + 1) ↔ (b < tl.length) := by omega
      simp [hiff]

private theorem decodeNum_replicate_false {x : List Bool} {gs : List Gate} {wFalse : Nat}
    (hf : wireVal x gs wFalse = false) (len : Nat) :
    decodeNum x gs (List.replicate len wFalse) = 0 := by
  induction len with
  | zero => rfl
  | succ len ih =>
    simp [List.replicate_succ, decodeNum, hf, ih]

private def emitAndList (inputs : Nat) (gs : List Gate) (acc : Nat) : List Nat → List Gate × Nat
  | [] => (gs, acc)
  | w :: ws =>
    let r := addAnd inputs gs acc w
    emitAndList inputs r.1 r.2 ws

private theorem emitAndList_spec {inputs : Nat} {gs : List Gate} {acc : Nat} {ws : List Nat}
    (hg : GoodGates inputs gs) (hacc : acc < inputs + gs.length)
    (hws : ∀ w ∈ ws, w < inputs + gs.length) :
    let r := emitAndList inputs gs acc ws
    Extends gs r.1 ∧ r.1.length = gs.length + ws.length ∧ GoodGates inputs r.1 ∧
    r.2 < inputs + r.1.length ∧
    ∀ x : List Bool, x.length = inputs →
      wireVal x r.1 r.2 = (wireVal x gs acc && ws.all (wireVal x gs)) := by
  induction ws generalizing gs acc with
  | nil =>
    refine ⟨Extends_refl gs, by simp [emitAndList], hg, hacc, fun x _ => by simp [emitAndList]⟩
  | cons w tl ih =>
    simp only [emitAndList]
    have h1 := addAnd_spec hg hacc (hws w (List.mem_cons_self ..))
    rcases h1 with ⟨he1, hl1, hg1, hw1, hv1⟩
    have htl : ∀ u ∈ tl, u < inputs + (addAnd inputs gs acc w).1.length := fun u hu => by
      have := hws u (List.mem_cons_of_mem _ hu); omega
    have h2 := ih hg1 hw1 htl
    rcases h2 with ⟨he2, hl2, hg2, hw2, hv2⟩
    refine ⟨Extends_trans he1 he2, by simp [hl2, hl1]; omega, hg2, hw2, ?_⟩
    intro x hx
    rw [hv2 x hx, hv1 x hx]
    have hall : tl.all (wireVal x (addAnd inputs gs acc w).1) = tl.all (wireVal x gs) := by
      rw [Bool.eq_iff_iff]
      simp only [List.all_eq_true]
      exact ⟨fun h u hu => by
          have hu_lt := hws u (List.mem_cons_of_mem _ hu)
          rw [← wireVal_extends he1 (by omega)]; exact h u hu,
        fun h u hu => by
          have hu_lt := hws u (List.mem_cons_of_mem _ hu)
          rw [wireVal_extends he1 (by omega)]; exact h u hu⟩
    rw [hall, List.all_cons, Bool.and_assoc]

private def emitMask (inputs : Nat) (gs : List Gate) (flag : Nat) : List Nat → List Gate × List Nat
  | [] => (gs, [])
  | w :: ws =>
    let r1 := addAnd inputs gs flag w
    let r2 := emitMask inputs r1.1 flag ws
    (r2.1, r1.2 :: r2.2)

private theorem emitMask_spec {inputs : Nat} {gs : List Gate} {flag : Nat} {ws : List Nat}
    (hg : GoodGates inputs gs) (hflag : flag < inputs + gs.length)
    (hws : ∀ w ∈ ws, w < inputs + gs.length) :
    let r := emitMask inputs gs flag ws
    Extends gs r.1 ∧ r.1.length = gs.length + ws.length ∧ GoodGates inputs r.1 ∧
    r.2.length = ws.length ∧ (∀ w ∈ r.2, w < inputs + r.1.length) ∧
    ∀ x : List Bool, x.length = inputs →
      decodeNum x r.1 r.2 = if wireVal x gs flag then decodeNum x gs ws else 0 := by
  induction ws generalizing gs with
  | nil =>
    refine ⟨Extends_refl gs, by simp [emitMask], hg, by simp [emitMask],
      fun _ h => by simp [emitMask] at h, fun x _ => by simp [emitMask, decodeNum]⟩
  | cons w tl ih =>
    simp only [emitMask]
    have h1 := addAnd_spec hg hflag (hws w (List.mem_cons_self ..))
    rcases h1 with ⟨he1, hl1, hg1, hw1, hv1⟩
    have htl : ∀ u ∈ tl, u < inputs + (addAnd inputs gs flag w).1.length := fun u hu => by
      have := hws u (List.mem_cons_of_mem _ hu); omega
    have h2 := ih hg1 (by omega) htl
    rcases h2 with ⟨he2, hl2, hg2, hlen2, hws2, hv2⟩
    refine ⟨Extends_trans he1 he2, by simp [hl2, hl1]; omega, hg2, by simp [hlen2], ?_, ?_⟩
    · intro u hu
      rcases List.mem_cons.mp hu with rfl | hu2
      · have := Extends_len he2; omega
      · exact hws2 u hu2
    · intro x hx
      simp only [decodeNum]
      rw [wireVal_extends he2 (by omega), hv1 x hx, hv2 x hx,
          wireVal_extends he1 (by omega),
          decodeNum_extends he1 (fun u hu => by have := hws u (List.mem_cons_of_mem _ hu); omega)]
      cases wireVal x gs flag <;> simp

private def emitAddAux (inputs : Nat) (gs : List Gate) (cin : Nat) :
    List Nat → List Nat → List Gate × List Nat
  | [], _ => (gs, [])
  | _, [] => (gs, [])
  | a :: as, b :: bs =>
    let r1 := addFullAdder inputs gs a b cin
    let r2 := emitAddAux inputs r1.1 r1.2.2 as bs
    (r2.1, r1.2.1 :: r2.2)

private theorem emitAddAux_spec {inputs : Nat} {gs : List Gate} {cin : Nat} {as bs : List Nat}
    (hg : GoodGates inputs gs) (hcin : cin < inputs + gs.length)
    (hlen : as.length = bs.length)
    (has : ∀ w ∈ as, w < inputs + gs.length) (hbs : ∀ w ∈ bs, w < inputs + gs.length) :
    let r := emitAddAux inputs gs cin as bs
    Extends gs r.1 ∧ r.1.length = gs.length + 9 * as.length ∧ GoodGates inputs r.1 ∧
    r.2.length = as.length ∧ (∀ w ∈ r.2, w < inputs + r.1.length) ∧
    ∀ x : List Bool, x.length = inputs →
      decodeNum x r.1 r.2 =
        (decodeNum x gs as + decodeNum x gs bs + (wireVal x gs cin).toNat) % 2 ^ as.length := by
  induction as generalizing gs cin bs with
  | nil =>
    cases bs with
    | nil =>
      refine ⟨Extends_refl gs, by simp [emitAddAux], hg, by simp [emitAddAux],
        fun _ h => by simp [emitAddAux] at h, fun x _ => by simp [emitAddAux, decodeNum, Nat.mod_one]⟩
    | cons _ _ => simp at hlen
  | cons a atl ih =>
    cases bs with
    | nil => simp at hlen
    | cons b btl =>
      simp only [List.length_cons] at hlen
      simp only [emitAddAux]
      have h1 := addFullAdder_spec hg (has a (List.mem_cons_self ..)) (hbs b (List.mem_cons_self ..)) hcin
      rcases h1 with ⟨he1, hl1, hg1, hws1, hwc1, hv1⟩
      have has1 : ∀ u ∈ atl, u < inputs + (addFullAdder inputs gs a b cin).1.length := fun u hu => by
        have := has u (List.mem_cons_of_mem _ hu); omega
      have hbs1 : ∀ u ∈ btl, u < inputs + (addFullAdder inputs gs a b cin).1.length := fun u hu => by
        have := hbs u (List.mem_cons_of_mem _ hu); omega
      have h2 := ih hg1 hwc1 (by omega) has1 hbs1
      rcases h2 with ⟨he2, hl2, hg2, hlen2, hws2, hv2⟩
      refine ⟨Extends_trans he1 he2, by simp; omega, hg2, by simp [hlen2], ?_, ?_⟩
      · intro u hu
        rcases List.mem_cons.mp hu with rfl | hu2
        · have := Extends_len he2; omega
        · exact hws2 u hu2
      · intro x hx
        simp only [decodeNum, List.length_cons]
        rw [wireVal_extends he2 (by omega), hv2 x hx,
            decodeNum_extends he1 (fun u hu => by have := has u (List.mem_cons_of_mem _ hu); omega),
            decodeNum_extends he1 (fun u hu => by have := hbs u (List.mem_cons_of_mem _ hu); omega)]
        have hfa := hv1 x hx
        set sv := (wireVal x (addFullAdder inputs gs a b cin).1 (addFullAdder inputs gs a b cin).2.1).toNat
        set cv := (wireVal x (addFullAdder inputs gs a b cin).1 (addFullAdder inputs gs a b cin).2.2).toNat
        set da := decodeNum x gs atl
        set db := decodeNum x gs btl
        have hsv : sv < 2 := by
          dsimp only [sv]
          cases wireVal x (addFullAdder inputs gs a b cin).1 (addFullAdder inputs gs a b cin).2.1 <;> decide
        have htot : (wireVal x gs a).toNat + 2 * da + ((wireVal x gs b).toNat + 2 * db) +
            (wireVal x gs cin).toNat = sv + 2 * (da + db + cv) := by omega
        rw [htot, Nat.pow_succ', mul_comm 2 (2 ^ atl.length)]
        have hmod : (sv + 2 * (da + db + cv)) % (2 ^ atl.length * 2) =
            sv + 2 * ((da + db + cv) % 2 ^ atl.length) := by
          set q := (da + db + cv) / 2 ^ atl.length
          set rem := (da + db + cv) % 2 ^ atl.length
          have hdiv := Nat.div_add_mod (da + db + cv) (2 ^ atl.length)
          have hrem : rem < 2 ^ atl.length := Nat.mod_lt _ (Nat.two_pow_pos _)
          have heq : sv + 2 * (da + db + cv) = (sv + 2 * rem) + (2 ^ atl.length * 2) * q := by
            have : da + db + cv = 2 ^ atl.length * q + rem := hdiv.symm
            nlinarith
          rw [heq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
        exact hmod.symm

private def emitAdd (inputs : Nat) (gs : List Gate) (wFalse : Nat) (as bs : List Nat) :
    List Gate × List Nat :=
  emitAddAux inputs gs wFalse as bs

private theorem emitAdd_spec {inputs : Nat} {gs : List Gate} {wFalse : Nat} {as bs : List Nat}
    (hg : GoodGates inputs gs) (hf : wFalse < inputs + gs.length)
    (hlen : as.length = bs.length)
    (has : ∀ w ∈ as, w < inputs + gs.length) (hbs : ∀ w ∈ bs, w < inputs + gs.length) :
    let r := emitAdd inputs gs wFalse as bs
    Extends gs r.1 ∧ r.1.length = gs.length + 9 * as.length ∧ GoodGates inputs r.1 ∧
    r.2.length = as.length ∧ (∀ w ∈ r.2, w < inputs + r.1.length) ∧
    ∀ x : List Bool, x.length = inputs → wireVal x gs wFalse = false →
      decodeNum x r.1 r.2 = (decodeNum x gs as + decodeNum x gs bs) % 2 ^ as.length := by
  unfold emitAdd
  have h := emitAddAux_spec hg hf hlen has hbs
  rcases h with ⟨he, hl, hgg, hrl, hws, hv⟩
  refine ⟨he, hl, hgg, hrl, hws, fun x hx hwf => by simpa [hwf] using hv x hx⟩

private def emitMaskAdd (inputs : Nat) (gs : List Gate) (wFalse f0 : Nat) (a : List Nat)
    (f1 : Nat) (b : List Nat) : List Gate × List Nat :=
  let r1 := emitMask inputs gs f0 a
  let r2 := emitMask inputs r1.1 f1 b
  emitAdd inputs r2.1 wFalse r1.2 r2.2

private theorem emitMaskAdd_spec {inputs : Nat} {gs : List Gate} {wFalse f0 f1 : Nat} {a b : List Nat}
    (hg : GoodGates inputs gs) (hwf : wFalse < inputs + gs.length)
    (hf0 : f0 < inputs + gs.length) (hf1 : f1 < inputs + gs.length)
    (hlen : a.length = b.length)
    (ha : ∀ w ∈ a, w < inputs + gs.length) (hb : ∀ w ∈ b, w < inputs + gs.length) :
    let r := emitMaskAdd inputs gs wFalse f0 a f1 b
    Extends gs r.1 ∧ r.1.length = gs.length + 11 * a.length ∧ GoodGates inputs r.1 ∧
    r.2.length = a.length ∧ (∀ w ∈ r.2, w < inputs + r.1.length) ∧
    ∀ x : List Bool, x.length = inputs → wireVal x gs wFalse = false →
      decodeNum x r.1 r.2 =
        ((if wireVal x gs f0 then decodeNum x gs a else 0) +
         (if wireVal x gs f1 then decodeNum x gs b else 0)) % 2 ^ a.length := by
  unfold emitMaskAdd
  have h1 := emitMask_spec hg hf0 ha
  rcases h1 with ⟨he1, hl1, hg1, hlen1, hws1, hv1⟩
  have hb1 : ∀ w ∈ b, w < inputs + (emitMask inputs gs f0 a).1.length := fun w hw => by
    have := hb w hw; omega
  have h2 := emitMask_spec (flag := f1) hg1 (by have := Extends_len he1; omega) hb1
  rcases h2 with ⟨he2, hl2, hg2, hlen2, hws2, hv2⟩
  have hws1' : ∀ w ∈ (emitMask inputs gs f0 a).2, w < inputs + (emitMask inputs (emitMask inputs gs f0 a).1 f1 b).1.length :=
    fun w hw => by have := hws1 w hw; have := Extends_len he2; omega
  have h3 := emitAdd_spec (wFalse := wFalse) hg2 (by have := Extends_len he1; have := Extends_len he2; omega) (by rw [hlen1, hlen2, hlen]) hws1' hws2
  rcases h3 with ⟨he3, hl3, hg3, hlen3, hws3, hv3⟩
  refine ⟨Extends_trans he1 (Extends_trans he2 he3), by rw [hl3, hl2, hl1, hlen1, hlen]; omega, hg3, by rw [hlen3, hlen1], hws3, ?_⟩
  intro x hx hwf_val
  have hwf2 : wireVal x (emitMask inputs (emitMask inputs gs f0 a).1 f1 b).1 wFalse = false := by
    rw [wireVal_extends (Extends_trans he1 he2) (by omega), hwf_val]
  rw [hv3 x hx hwf2, hlen1,
      decodeNum_extends he2 (fun w hw => by have := hws1 w hw; omega),
      hv1 x hx, hv2 x hx,
      wireVal_extends he1 (by omega),
      decodeNum_extends he1 (fun w hw => by have := hb w hw; omega)]

private def emitSumList (inputs bits : Nat) (gs : List Gate) (wFalse : Nat) :
    List (List Nat) → List Gate × List Nat
  | [] => (gs, List.replicate bits wFalse)
  | num :: rest =>
    let r1 := emitSumList inputs bits gs wFalse rest
    emitAdd inputs r1.1 wFalse num r1.2

private theorem emitSumList_spec {inputs bits : Nat} {gs : List Gate} {wFalse : Nat}
    {nums : List (List Nat)}
    (hg : GoodGates inputs gs) (hwf : wFalse < inputs + gs.length)
    (hnums : ∀ num ∈ nums, num.length = bits ∧ ∀ w ∈ num, w < inputs + gs.length) :
    let r := emitSumList inputs bits gs wFalse nums
    Extends gs r.1 ∧ r.1.length = gs.length + 9 * bits * nums.length ∧ GoodGates inputs r.1 ∧
    r.2.length = bits ∧ (∀ w ∈ r.2, w < inputs + r.1.length) ∧
    ∀ x : List Bool, x.length = inputs → wireVal x gs wFalse = false →
      decodeNum x r.1 r.2 = (nums.map (decodeNum x gs)).sum % 2 ^ bits := by
  induction nums generalizing gs with
  | nil =>
    refine ⟨Extends_refl gs, by simp [emitSumList], hg, by simp [emitSumList],
      fun w hw => by simp [emitSumList] at hw; exact hw.2 ▸ hwf,
      fun x _ hwf_v => by simp [emitSumList, decodeNum_replicate_false hwf_v]⟩
  | cons num rest ih =>
    simp only [emitSumList]
    have hrest : ∀ u ∈ rest, u.length = bits ∧ ∀ w ∈ u, w < inputs + gs.length :=
      fun u hu => hnums u (List.mem_cons_of_mem _ hu)
    have h1 := ih hg hwf hrest
    rcases h1 with ⟨he1, hl1, hg1, hlen1, hws1, hv1⟩
    have hnum := hnums num (List.mem_cons_self ..)
    have hnum1 : ∀ w ∈ num, w < inputs + (emitSumList inputs bits gs wFalse rest).1.length :=
      fun w hw => by have := hnum.2 w hw; have := Extends_len he1; omega
    have h2 := emitAdd_spec (wFalse := wFalse) hg1 (by have := Extends_len he1; omega) (by rw [hnum.1, hlen1]) hnum1 hws1
    rcases h2 with ⟨he2, hl2, hg2, hlen2, hws2, hv2⟩
    refine ⟨Extends_trans he1 he2, by simp only [List.length_cons]; rw [hl2, hl1, hnum.1]; ring,
      hg2, by omega, hws2, ?_⟩
    intro x hx hwf_v
    have hwf1 : wireVal x (emitSumList inputs bits gs wFalse rest).1 wFalse = false := by
      rw [wireVal_extends he1 (by omega), hwf_v]
    rw [hv2 x hx hwf1, hnum.1, hv1 x hx hwf_v,
        decodeNum_extends he1 (fun w hw => by have := hnum.2 w hw; omega)]
    simp only [List.map_cons, List.sum_cons]
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]

private def tableWire (w i pat : Nat) : Nat :=
  i * 2 ^ (w + 1) + pat

private def allowWire (m w j : Nat) (b : Bool) : Nat :=
  m * 2 ^ (w + 1) + 2 * j + b.toNat

private theorem tableWire_lt {n m w i pat : Nat} (hi : i < m) (hp : pat < 2 ^ (w + 1)) :
    tableWire w i pat < m * 2 ^ (w + 1) + 2 * n := by
  unfold tableWire
  have hmul : i * 2 ^ (w + 1) + 2 ^ (w + 1) ≤ m * 2 ^ (w + 1) := by
    have : i + 1 ≤ m := hi
    calc i * 2 ^ (w + 1) + 2 ^ (w + 1) = (i + 1) * 2 ^ (w + 1) := by ring
      _ ≤ m * 2 ^ (w + 1) := Nat.mul_le_mul_right _ this
  omega

private theorem allowWire_lt {n m w j : Nat} (hj : j < n) (b : Bool) :
    allowWire m w j b < m * 2 ^ (w + 1) + 2 * n := by
  unfold allowWire
  cases b <;> simp <;> omega

private theorem wireVal_tableWire {n m w i pat : Nat} (hn : 0 < n) (hm : 0 < m)
    (hi : i < m) (hp : pat < 2 ^ (w + 1))
    (table : Fin m → (Fin (w + 1) → Bool) → Bool) (allow : Fin n → Bool → Bool)
    (gs : List Gate) :
    let tableInputs := m * 2 ^ (w + 1)
    let inputs := tableInputs + 2 * n
    let wiresIn := List.ofFn (fun a : Fin inputs =>
      if a.val < tableInputs then
        table ⟨(a.val / 2 ^ (w + 1)) % m, Nat.mod_lt _ hm⟩
          (fun b => (a.val % 2 ^ (w + 1)).testBit b.val)
      else
        let t := a.val - tableInputs
        allow ⟨(t / 2) % n, Nat.mod_lt _ hn⟩ (decide (t % 2 = 1)))
    wireVal wiresIn gs (tableWire w i pat) = table ⟨i, hi⟩ (fun b => pat.testBit b.val) := by
  intro tableInputs inputs wiresIn
  have hlt_ti : tableWire w i pat < tableInputs := by
    unfold tableWire tableInputs
    have : (i + 1) * 2 ^ (w + 1) ≤ m * 2 ^ (w + 1) := Nat.mul_le_mul_right _ hi
    nlinarith
  have hlt_in : tableWire w i pat < wiresIn.length := by
    simp only [wiresIn, List.length_ofFn, inputs]; omega
  have hext : Extends [] gs := ⟨gs, by simp⟩
  rw [wireVal_extends hext (by simpa using hlt_in)]
  unfold wireVal evalW
  simp only [List.foldl_nil, wiresIn, List.getD_eq_getElem?_getD]
  have hidx : tableWire w i pat < inputs := by omega
  rw [List.getElem?_eq_getElem (by simp [List.length_ofFn]; exact hidx)]
  simp only [Option.getD_some, List.getElem_ofFn, hlt_ti, ↓reduceIte]
  have hdiv : tableWire w i pat / 2 ^ (w + 1) = i := by
    unfold tableWire
    rw [mul_comm i (2 ^ (w + 1)), add_comm,
        Nat.add_mul_div_left _ _ (Nat.two_pow_pos (w + 1)),
        Nat.div_eq_of_lt hp, Nat.zero_add]
  have hmod : tableWire w i pat % 2 ^ (w + 1) = pat := by
    unfold tableWire
    rw [mul_comm i (2 ^ (w + 1)), add_comm,
        Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hp]
  simp only [hdiv, hmod, Nat.mod_eq_of_lt hi]

private theorem wireVal_allowWire {n m w j : Nat} (hn : 0 < n) (hm : 0 < m)
    (hj : j < n) (b : Bool)
    (table : Fin m → (Fin (w + 1) → Bool) → Bool) (allow : Fin n → Bool → Bool)
    (gs : List Gate) :
    let tableInputs := m * 2 ^ (w + 1)
    let inputs := tableInputs + 2 * n
    let wiresIn := List.ofFn (fun a : Fin inputs =>
      if a.val < tableInputs then
        table ⟨(a.val / 2 ^ (w + 1)) % m, Nat.mod_lt _ hm⟩
          (fun b => (a.val % 2 ^ (w + 1)).testBit b.val)
      else
        let t := a.val - tableInputs
        allow ⟨(t / 2) % n, Nat.mod_lt _ hn⟩ (decide (t % 2 = 1)))
    wireVal wiresIn gs (allowWire m w j b) = allow ⟨j, hj⟩ b := by
  intro tableInputs inputs wiresIn
  have hge_ti : ¬ allowWire m w j b < tableInputs := by unfold allowWire tableInputs; omega
  have hlt_in : allowWire m w j b < wiresIn.length := by
    simp only [wiresIn, List.length_ofFn, inputs]
    exact allowWire_lt hj b
  have hext : Extends [] gs := ⟨gs, by simp⟩
  rw [wireVal_extends hext (by simpa using hlt_in)]
  unfold wireVal evalW
  simp only [List.foldl_nil, wiresIn, List.getD_eq_getElem?_getD]
  have hidx : allowWire m w j b < inputs := allowWire_lt hj b
  rw [List.getElem?_eq_getElem (by simp [List.length_ofFn]; exact hidx)]
  simp only [Option.getD_some, List.getElem_ofFn, hge_ti, ↓reduceIte]
  have hsub : allowWire m w j b - tableInputs = 2 * j + b.toNat := by unfold allowWire tableInputs; omega
  have hdiv : (2 * j + b.toNat) / 2 = j := by cases b <;> (simp only [Bool.toNat_false, Bool.toNat_true]; omega)
  have hdec : decide ((2 * j + b.toNat) % 2 = 1) = b := by cases b <;> simp
  simp only [hsub, hdiv, hdec, Nat.mod_eq_of_lt hj]

private def buildD0Step (inputs m w : Nat) (wFalse : Nat) (t : Nat)
    (st : List Gate × List Nat) : List Gate × List Nat :=
  let (gs, cnt) := st
  if t < m then
    let pat0 := packBits (w + 1) (fun _ => false)
    let pat1 := packBits (w + 1) (fun _ => true)
    let r0 := addAnd inputs gs (allowWire m w t false) (tableWire w t pat0)
    let r1 := addAnd inputs r0.1 (allowWire m w t true) (tableWire w t pat1)
    emitMaskAdd inputs r1.1 wFalse r0.2 cnt r1.2 cnt
  else
    emitMaskAdd inputs gs wFalse (allowWire m w t false) cnt (allowWire m w t true) cnt

private def buildD0 (n m w : Nat) : List Gate × List Nat :=
  let inputs := m * 2 ^ (w + 1) + 2 * n
  let rF := addFalse inputs []
  let rT := addTrue inputs rF.1
  let initCnt := rT.2 :: List.replicate n rF.2
  (List.range n).foldl (fun st t => buildD0Step inputs m w rF.2 t st) (rT.1, initCnt)

private def dpWindowPat (n w h' : Nat) (c : Bool) : Nat :=
  packBits (w + 1) (fun p => (2 * h' + c.toNat).testBit (p % n))

private def dpWrapPat (n w d α h i : Nat) : Nat :=
  packBits (w + 1) (fun p =>
    let q := (i + p) % n
    if n - d ≤ q then h.testBit (q - (n - d)) else α.testBit q)

private def buildInitFlags (inputs m w d : Nat) (wTrue : Nat) :
    List Gate → Nat → List Gate × (Nat → Nat)
  | gs, 0 => (gs, fun _ => wTrue)
  | gs, h + 1 =>
    let rPrev := buildInitFlags inputs m w d wTrue gs h
    let ws := (List.range d).map (fun j => allowWire m w j (h.testBit j))
    let rNow := emitAndList inputs rPrev.1 wTrue ws
    (rNow.1, fun x => if x = h then rNow.2 else rPrev.2 x)

private def buildDPStepLoop (inputs n m w d : Nat) (wFalse : Nat) (t : Nat)
    (prevCnt : Nat → Nat → List Nat) :
    List Gate → List (Nat × Nat) → List Gate × (Nat → Nat → List Nat)
  | gs, [] => (gs, fun _ _ => [])
  | gs, (α, h') :: rest =>
    let b := h'.testBit (d - 1)
    let h0 := (2 * h') % 2 ^ d
    let h1 := h0 + 1
    let rFlags : List Gate × Nat × Nat :=
      if t - d < m then
        let r0 := addAnd inputs gs (allowWire m w t b) (tableWire w (t - d) (dpWindowPat n w h' false))
        let r1 := addAnd inputs r0.1 (allowWire m w t b) (tableWire w (t - d) (dpWindowPat n w h' true))
        (r1.1, r0.2, r1.2)
      else
        (gs, allowWire m w t b, allowWire m w t b)
    let rAdd := emitMaskAdd inputs rFlags.1 wFalse rFlags.2.1 (prevCnt α h0) rFlags.2.2 (prevCnt α h1)
    let rRest := buildDPStepLoop inputs n m w d wFalse t prevCnt rAdd.1 rest
    (rRest.1, fun α' h'' => if α' = α ∧ h'' = h' then rAdd.2 else rRest.2 α' h'')

private def allPairs (e d : Nat) : List (Nat × Nat) :=
  (List.range (2 ^ e)).flatMap (fun α => (List.range (2 ^ d)).map (fun h => (α, h)))

private def buildWrapLoop (inputs n m w d e : Nat) (wTrue : Nat)
    (finalCnt : Nat → Nat → List Nat) :
    List Gate → List (Nat × Nat) → List Gate × List (List Nat)
  | gs, [] => (gs, [])
  | gs, (α, h) :: rest =>
    let ws := (List.range e).map (fun k => tableWire w (n - d + k) (dpWrapPat n w d α h (n - d + k)))
    let rFlag := emitAndList inputs gs wTrue ws
    let rMask := emitMask inputs rFlag.1 rFlag.2 (finalCnt α h)
    let rRest := buildWrapLoop inputs n m w d e wTrue finalCnt rMask.1 rest
    (rRest.1, rMask.2 :: rRest.2)

private def buildDPos (n m w : Nat) : List Gate × List Nat :=
  let inputs := m * 2 ^ (w + 1) + 2 * n
  let d := min w (n - 1)
  let e := m + d - n
  let rF := addFalse inputs []
  let rT := addTrue inputs rF.1
  let rInit := buildInitFlags inputs m w d rT.2 rT.1 (2 ^ d)
  let zeroCnt := List.replicate (n + 1) rF.2
  let initTable : Nat → Nat → List Nat := fun α h =>
    if h % 2 ^ e = α then rInit.2 h :: List.replicate n rF.2 else zeroCnt
  let pairs := allPairs e d
  let rDP := (List.range (n - d)).foldl
    (fun (st : List Gate × (Nat → Nat → List Nat)) stepIdx =>
      buildDPStepLoop inputs n m w d rF.2 (d + stepIdx) st.2 st.1 pairs)
    (rInit.1, initTable)
  let rWrap := buildWrapLoop inputs n m w d e rT.2 rDP.2 rDP.1 pairs
  emitSumList inputs (n + 1) rWrap.1 rF.2 rWrap.2

private theorem allPairs_len (e d : Nat) : (allPairs e d).length = 2 ^ (d + e) := by
  unfold allPairs
  rw [List.length_flatMap]
  have hmap : ((List.range (2 ^ e)).map (fun α => ((List.range (2 ^ d)).map (fun h => (α, h))).length)) =
      List.replicate (2 ^ e) (2 ^ d) := by
    apply List.ext_getElem
    · simp
    · intro i hi1 hi2
      simp
  rw [hmap, List.sum_replicate, smul_eq_mul, Nat.pow_add]
  ring

private theorem allPairs_mem {e d α h : Nat} :
    (α, h) ∈ allPairs e d ↔ α < 2 ^ e ∧ h < 2 ^ d := by
  unfold allPairs
  simp

private theorem allPairs_nodup (e d : Nat) : (allPairs e d).Nodup := by
  unfold allPairs
  rw [List.nodup_flatMap]
  refine ⟨?_, ?_⟩
  · intro α _
    exact List.Nodup.map (fun a b hab => by injection hab) List.nodup_range
  · rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    simp only [List.getElem_range]
    intro p hp1 hp2
    simp only [List.mem_map] at hp1 hp2
    rcases hp1 with ⟨_, _, rfl⟩
    rcases hp2 with ⟨_, _, heq⟩
    have : j = i := by injection heq
    omega

private theorem buildD0_spec {n m w : Nat} (hn : 0 < n) (hm : 0 < m) (hmn : m ≤ n)
    (hd0 : min w (n - 1) = 0) :
    let tableInputs := m * 2 ^ (w + 1)
    let inputs := tableInputs + 2 * n
    let r := buildD0 n m w
    GoodGates inputs r.1 ∧
    r.1.length ≤ 16 * (n + 1) ^ 2 * 2 ^ (0 + (m + 0 - n)) + 2 ∧
    r.2.length = n + 1 ∧ (∀ w' ∈ r.2, w' < inputs + r.1.length) ∧
    ∀ (table : Fin m → (Fin (w + 1) → Bool) → Bool) (allow : Fin n → Bool → Bool),
      let wiresIn := List.ofFn (fun a : Fin inputs =>
        if a.val < tableInputs then
          table ⟨(a.val / 2 ^ (w + 1)) % m, Nat.mod_lt _ hm⟩
            (fun b => (a.val % 2 ^ (w + 1)).testBit b.val)
        else
          let t := a.val - tableInputs
          allow ⟨(t / 2) % n, Nat.mod_lt _ hn⟩ (decide (t % 2 = 1)))
      let sols := Finset.univ.filter (fun z : Fin (2 ^ n) =>
        (∀ j : Fin n, allow j (z.val.testBit j.val) = true) ∧
        ∀ i : Fin m, table i (fun p => z.val.testBit ((i.val + p.val) % n)) = true)
      decodeNum wiresIn r.1 r.2 = sols.card := by
  intro tableInputs inputs
  have hinputs : inputs = m * 2 ^ (w + 1) + 2 * n := rfl
  let rF := addFalse inputs []
  let rT := addTrue inputs rF.1
  let initCnt := rT.2 :: List.replicate n rF.2
  have hF := addFalse_spec (GoodGates_nil inputs)
  have hT := addTrue_spec hF.2.2.1
  have hFLen : rF.1.length = 1 := hF.2.1
  have hTLen : rT.1.length = 2 := by rw [show rT.1.length = rF.1.length + 1 from hT.2.1, hFLen]
  have hFT : Extends rF.1 rT.1 := hT.1
  have hwf_F : rF.2 < inputs + rF.1.length := hF.2.2.2.1
  have hwf_lt : rF.2 < inputs + rT.1.length := by omega
  have hwt_lt : rT.2 < inputs + rT.1.length := hT.2.2.2.1

  have hloop : ∀ t, t ≤ n →
      let st := (List.range t).foldl (fun st j => buildD0Step inputs m w rF.2 j st) (rT.1, initCnt)
      Extends rT.1 st.1 ∧
      st.1.length ≤ 2 + t * (2 + 11 * (n + 1)) ∧
      GoodGates inputs st.1 ∧
      st.2.length = n + 1 ∧
      (∀ u ∈ st.2, u < inputs + st.1.length) ∧
      ∀ (table : Fin m → (Fin (w + 1) → Bool) → Bool) (allow : Fin n → Bool → Bool),
        let wiresIn := List.ofFn (fun a : Fin inputs =>
          if a.val < tableInputs then
            table ⟨(a.val / 2 ^ (w + 1)) % m, Nat.mod_lt _ hm⟩
              (fun b => (a.val % 2 ^ (w + 1)).testBit b.val)
          else
            let t' := a.val - tableInputs
            allow ⟨(t' / 2) % n, Nat.mod_lt _ hn⟩ (decide (t' % 2 = 1)))
        decodeNum wiresIn st.1 st.2 =
          (Finset.univ.filter (fun z : Fin (2 ^ t) =>
            (∀ j : Fin n, j.val < t → allow j (z.val.testBit j.val) = true) ∧
            ∀ i : Fin m, i.val < t → table i (fun _ => z.val.testBit i.val) = true)).card := by
    intro t
    induction t with
    | zero =>
      intro _
      refine ⟨Extends_refl rT.1, by simp [hTLen], hT.2.2.1, by simp [initCnt], ?_, ?_⟩
      · intro u hu
        simp only [List.range_zero, List.foldl_nil, initCnt, List.mem_cons, List.mem_replicate] at hu ⊢
        rcases hu with rfl | ⟨_, rfl⟩ <;> omega
      · intro table allow wiresIn
        have hlen_x : wiresIn.length = inputs := by simp [wiresIn]
        have hwf_v : wireVal wiresIn rT.1 rF.2 = false := by
          rw [wireVal_extends hFT (by omega), hF.2.2.2.2 wiresIn hlen_x]
        have hwt_v : wireVal wiresIn rT.1 rT.2 = true := hT.2.2.2.2 wiresIn hlen_x
        simp only [List.range_zero, List.foldl_nil, initCnt, decodeNum, hwt_v,
          decodeNum_replicate_false hwf_v]
        have hcard : (Finset.univ.filter (fun z : Fin (2 ^ 0) =>
            (∀ j : Fin n, j.val < 0 → allow j (z.val.testBit j.val) = true) ∧
            ∀ i : Fin m, i.val < 0 → table i (fun _ => z.val.testBit i.val) = true)).card = 1 := by
          have : (Finset.univ.filter (fun z : Fin (2 ^ 0) =>
              (∀ j : Fin n, j.val < 0 → allow j (z.val.testBit j.val) = true) ∧
              ∀ i : Fin m, i.val < 0 → table i (fun _ => z.val.testBit i.val) = true)) = Finset.univ := by
            ext z; simp
          rw [this, Finset.card_univ, Fintype.card_fin]; rfl
        exact hcard.symm
    | succ t ih =>
      intro ht
      rcases ih (by omega) with ⟨hext, hlen_g, hgg, hlen_c, hws_c, hval⟩
      set st := (List.range t).foldl (fun st j => buildD0Step inputs m w rF.2 j st) (rT.1, initCnt)
      have hfold : (List.range (t + 1)).foldl (fun st j => buildD0Step inputs m w rF.2 j st) (rT.1, initCnt) =
          buildD0Step inputs m w rF.2 t st := by
        rw [List.range_succ, List.foldl_append]; rfl
      rw [hfold]
      have hwf_st : rF.2 < inputs + st.1.length := by have := Extends_len hext; omega

      have hstep_comb : ∀ (table : Fin m → (Fin (w + 1) → Bool) → Bool) (allow : Fin n → Bool → Bool),
          let ok : Bool → Bool := fun b =>
            if htm : t < m then allow ⟨t, by omega⟩ b && table ⟨t, htm⟩ (fun _ => b)
            else allow ⟨t, by omega⟩ b
          let cardT := (Finset.univ.filter (fun z : Fin (2 ^ t) =>
            (∀ j : Fin n, j.val < t → allow j (z.val.testBit j.val) = true) ∧
            ∀ i : Fin m, i.val < t → table i (fun _ => z.val.testBit i.val) = true)).card
          (Finset.univ.filter (fun z : Fin (2 ^ (t + 1)) =>
            (∀ j : Fin n, j.val < t + 1 → allow j (z.val.testBit j.val) = true) ∧
            ∀ i : Fin m, i.val < t + 1 → table i (fun _ => z.val.testBit i.val) = true)).card =
          (if ok false then cardT else 0) + (if ok true then cardT else 0) := by
        intro table allow ok cardT
        let P : Fin (2 ^ (t + 1)) → Prop := fun z =>
          (∀ j : Fin n, j.val < t + 1 → allow j (z.val.testBit j.val) = true) ∧
          ∀ i : Fin m, i.val < t + 1 → table i (fun _ => z.val.testBit i.val) = true
        let Q : Fin (2 ^ t) → Prop := fun z =>
          (∀ j : Fin n, j.val < t → allow j (z.val.testBit j.val) = true) ∧
          ∀ i : Fin m, i.val < t → table i (fun _ => z.val.testBit i.val) = true
        have hpart : (Finset.univ.filter P).card =
            (Finset.univ.filter (fun z : Fin (2 ^ (t + 1)) => P z ∧ z.val.testBit t = false)).card +
            (Finset.univ.filter (fun z : Fin (2 ^ (t + 1)) => P z ∧ z.val.testBit t = true)).card := by
          rw [← Finset.card_union_of_disjoint]
          · congr 1; ext z; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
            cases z.val.testBit t <;> simp
          · rw [Finset.disjoint_left]; intro z hz1 hz2
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz1 hz2
            rw [hz1.2] at hz2; cases hz2.2
        have hbranch : ∀ b : Bool,
            (Finset.univ.filter (fun z : Fin (2 ^ (t + 1)) => P z ∧ z.val.testBit t = b)).card =
              if ok b then cardT else 0 := by
          intro b
          cases hok : ok b
          · simp only [Bool.false_eq_true, ↓reduceIte, Finset.card_eq_zero]
            rw [Finset.eq_empty_iff_forall_notMem]
            intro z hz
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
            rcases hz with ⟨⟨h1, h2⟩, hbt⟩
            have ha := h1 ⟨t, by omega⟩ (Nat.lt_succ_self t)
            rw [hbt] at ha
            by_cases htm : t < m
            · have htb := h2 ⟨t, htm⟩ (Nat.lt_succ_self t)
              simp only [hbt] at htb
              simp [ok, htm, ha, htb] at hok
            · simp [ok, htm, ha] at hok
          · simp only [↓reduceIte]
            apply Finset.card_bij (fun z _ => ⟨z.val % 2 ^ t, Nat.mod_lt _ (Nat.two_pow_pos t)⟩)
            · intro z hz
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
              refine ⟨fun j hj => ?_, fun i hi => ?_⟩
              · have := hz.1.1 j (by omega)
                rw [Nat.testBit_mod_two_pow, decide_eq_true hj, Bool.true_and]; exact this
              · have := hz.1.2 i (by omega)
                have hfeq : (fun _ : Fin (w + 1) => (z.val % 2 ^ t).testBit i.val) =
                    (fun _ : Fin (w + 1) => z.val.testBit i.val) := by
                  funext _; rw [Nat.testBit_mod_two_pow, decide_eq_true hi, Bool.true_and]
                rw [hfeq]; exact this
            · intro z1 hz1 z2 hz2 heq
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz1 hz2
              have hmod : z1.val % 2 ^ t = z2.val % 2 ^ t := congrArg Fin.val heq
              apply Fin.ext
              apply Nat.eq_of_testBit_eq
              intro j
              by_cases hj : j < t
              · have h1 := congrArg (fun x => x.testBit j) hmod
                simpa [Nat.testBit_mod_two_pow, hj] using h1
              · by_cases hj2 : j = t
                · subst hj2; rw [hz1.2, hz2.2]
                · rw [testBit_false_of_ge z1.isLt (by omega), testBit_false_of_ge z2.isLt (by omega)]
            · intro z0 hz0
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz0
              have hz_lt : z0.val + b.toNat * 2 ^ t < 2 ^ (t + 1) := by
                have hb : b.toNat ≤ 1 := by cases b <;> simp
                have : 2 ^ (t + 1) = 2 ^ t + 2 ^ t := by rw [Nat.pow_succ]; omega
                have := z0.isLt; nlinarith
              refine ⟨⟨z0.val + b.toNat * 2 ^ t, hz_lt⟩, ?_, ?_⟩
              · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                have htb : (z0.val + b.toNat * 2 ^ t).testBit t = b := by
                  rw [testBit_add_bool_mul_pow z0.isLt b t]; simp
                refine ⟨⟨fun j hj => ?_, fun i hi => ?_⟩, htb⟩
                · rw [testBit_add_bool_mul_pow z0.isLt b j.val]
                  by_cases hlt : j.val < t
                  · simp only [hlt, ↓reduceIte]; exact hz0.1 j hlt
                  · have hjeq : j.val = t := by omega
                    have hjfin : j = ⟨t, by omega⟩ := Fin.ext hjeq
                    simp only [hlt, ↓reduceIte]
                    simp only [hjeq, ↓reduceIte]
                    rw [hjfin]
                    by_cases htm : t < m
                    · simp [ok, htm] at hok; exact hok.1
                    · simp [ok, htm] at hok; exact hok
                · by_cases hlt : i.val < t
                  · have hfeq : (fun _ : Fin (w + 1) => (z0.val + b.toNat * 2 ^ t).testBit i.val) =
                        (fun _ : Fin (w + 1) => z0.val.testBit i.val) := by
                      funext _; rw [testBit_add_bool_mul_pow z0.isLt b i.val]; simp [hlt]
                    rw [hfeq]; exact hz0.2 i hlt
                  · have hieq : i.val = t := by omega
                    have htm : t < m := by omega
                    have hifin : i = ⟨t, htm⟩ := Fin.ext hieq
                    have hfeq : (fun _ : Fin (w + 1) => (z0.val + b.toNat * 2 ^ t).testBit i.val) =
                        (fun _ : Fin (w + 1) => b) := by
                      funext _; rw [hieq, htb]
                    rw [hfeq, hifin]
                    simp [ok, htm] at hok
                    exact hok.2
              · apply Fin.ext
                dsimp only
                rw [mul_comm b.toNat (2 ^ t), Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt z0.isLt]
        rw [hpart, hbranch false, hbranch true]
      unfold buildD0Step
      by_cases htm : t < m
      · simp only [htm, ↓reduceIte]
        have ha0 : allowWire m w t false < inputs + st.1.length := by
          have := allowWire_lt (n := n) (m := m) (w := w) (j := t) (by omega) false; rw [hinputs]; omega
        have ha1 : allowWire m w t true < inputs + st.1.length := by
          have := allowWire_lt (n := n) (m := m) (w := w) (j := t) (by omega) true; rw [hinputs]; omega
        have ht0 : tableWire w t (packBits (w + 1) (fun _ => false)) < inputs + st.1.length := by
          have := tableWire_lt (n := n) (m := m) (w := w) (i := t) htm (packBits_lt (w + 1) (fun _ => false)); rw [hinputs]; omega
        have ht1 : tableWire w t (packBits (w + 1) (fun _ => true)) < inputs + st.1.length := by
          have := tableWire_lt (n := n) (m := m) (w := w) (i := t) htm (packBits_lt (w + 1) (fun _ => true)); rw [hinputs]; omega
        have hr0 := addAnd_spec hgg ha0 ht0
        set r0 := addAnd inputs st.1 (allowWire m w t false) (tableWire w t (packBits (w + 1) (fun _ => false)))
        rcases hr0 with ⟨he0, hl0, hg0, hw0, hv0⟩
        have hr1 := addAnd_spec (a := allowWire m w t true) (b := tableWire w t (packBits (w + 1) (fun _ => true))) hg0 (by omega) (by omega)
        set r1 := addAnd inputs r0.1 (allowWire m w t true) (tableWire w t (packBits (w + 1) (fun _ => true)))
        rcases hr1 with ⟨he1, hl1, hg1, hw1, hv1⟩
        have hws_c1 : ∀ u ∈ st.2, u < inputs + r1.1.length :=
          fun u hu => by have := hws_c u hu; have := Extends_len he0; have := Extends_len he1; omega
        have hma := emitMaskAdd_spec (wFalse := rF.2) (f0 := r0.2) (f1 := r1.2) hg1
          (by have := Extends_len he0; have := Extends_len he1; omega)
          (by have := Extends_len he1; omega) hw1 rfl hws_c1 hws_c1
        rcases hma with ⟨hema, hlma, hgma, hlenc, hwsc, hvma⟩
        refine ⟨Extends_trans hext (Extends_trans he0 (Extends_trans he1 hema)),
          by rw [hlma, hl1, hl0, hlen_c]; nlinarith, hgma, by omega, hwsc, ?_⟩
        intro table allow
        let wiresIn := List.ofFn (fun a : Fin inputs =>
          if a.val < tableInputs then
            table ⟨(a.val / 2 ^ (w + 1)) % m, Nat.mod_lt _ hm⟩
              (fun b => (a.val % 2 ^ (w + 1)).testBit b.val)
          else
            let t' := a.val - tableInputs
            allow ⟨(t' / 2) % n, Nat.mod_lt _ hn⟩ (decide (t' % 2 = 1)))
        have hlen_x : wiresIn.length = inputs := by simp [wiresIn]
        have hwf_v : wireVal wiresIn r1.1 rF.2 = false := by
          rw [wireVal_extends (Extends_trans hFT (Extends_trans hext (Extends_trans he0 he1))) (by omega),
              hF.2.2.2.2 wiresIn hlen_x]
        rw [hvma wiresIn hlen_x hwf_v, hlen_c,
            wireVal_extends he1 (by omega), hv0 wiresIn hlen_x, hv1 wiresIn hlen_x,
            wireVal_allowWire hn hm (by omega) false table allow,
            wireVal_allowWire hn hm (by omega) true table allow,
            wireVal_tableWire hn hm htm (packBits_lt _ _) table allow,
            wireVal_tableWire hn hm htm (packBits_lt _ _) table allow,
            decodeNum_extends (Extends_trans he0 he1) (fun u hu => by have := hws_c u hu; omega),
            hval table allow]
        have hp0 : (fun b : Fin (w + 1) => (packBits (w + 1) (fun _ => false)).testBit b.val) = (fun _ => false) := by
          funext b; rw [packBits_testBit]; simp [b.isLt]
        have hp1 : (fun b : Fin (w + 1) => (packBits (w + 1) (fun _ => true)).testBit b.val) = (fun _ => true) := by
          funext b; rw [packBits_testBit]; simp [b.isLt]
        rw [hp0, hp1]
        have hcomb := hstep_comb table allow
        simp only [htm, ↓reduceDIte] at hcomb
        rw [← hcomb]
        apply Nat.mod_eq_of_lt
        have hcard_le : (Finset.univ.filter (fun z : Fin (2 ^ (t + 1)) =>
            (∀ j : Fin n, j.val < t + 1 → allow j (z.val.testBit j.val) = true) ∧
            ∀ i : Fin m, i.val < t + 1 → table i (fun _ => z.val.testBit i.val) = true)).card ≤ 2 ^ (t + 1) := by
          have := Finset.card_filter_le (Finset.univ : Finset (Fin (2 ^ (t + 1))))
            (fun z => (∀ j : Fin n, j.val < t + 1 → allow j (z.val.testBit j.val) = true) ∧
              ∀ i : Fin m, i.val < t + 1 → table i (fun _ => z.val.testBit i.val) = true)
          simpa using this
        have hpow_le : 2 ^ (t + 1) ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) ht
        have hlt2 : 2 ^ n < 2 ^ (n + 1) := Nat.pow_lt_pow_right (by omega) (by omega)
        omega
      · simp only [htm, ↓reduceIte]
        have ha0 : allowWire m w t false < inputs + st.1.length := by
          have := allowWire_lt (n := n) (m := m) (w := w) (j := t) (by omega) false; rw [hinputs]; omega
        have ha1 : allowWire m w t true < inputs + st.1.length := by
          have := allowWire_lt (n := n) (m := m) (w := w) (j := t) (by omega) true; rw [hinputs]; omega
        have hma := emitMaskAdd_spec hgg hwf_st ha0 ha1 rfl hws_c hws_c
        rcases hma with ⟨hema, hlma, hgma, hlenc, hwsc, hvma⟩
        refine ⟨Extends_trans hext hema, by rw [hlma, hlen_c]; nlinarith, hgma, by omega, hwsc, ?_⟩
        intro table allow
        let wiresIn := List.ofFn (fun a : Fin inputs =>
          if a.val < tableInputs then
            table ⟨(a.val / 2 ^ (w + 1)) % m, Nat.mod_lt _ hm⟩
              (fun b => (a.val % 2 ^ (w + 1)).testBit b.val)
          else
            let t' := a.val - tableInputs
            allow ⟨(t' / 2) % n, Nat.mod_lt _ hn⟩ (decide (t' % 2 = 1)))
        have hlen_x : wiresIn.length = inputs := by simp [wiresIn]
        have hwf_v : wireVal wiresIn st.1 rF.2 = false := by
          rw [wireVal_extends (Extends_trans hFT hext) (by omega),
              hF.2.2.2.2 wiresIn hlen_x]
        rw [hvma wiresIn hlen_x hwf_v, hlen_c,
            wireVal_allowWire hn hm (by omega) false table allow,
            wireVal_allowWire hn hm (by omega) true table allow,
            hval table allow]
        have hcomb := hstep_comb table allow
        simp only [htm, ↓reduceDIte] at hcomb
        rw [← hcomb]
        apply Nat.mod_eq_of_lt
        have hcard_le : (Finset.univ.filter (fun z : Fin (2 ^ (t + 1)) =>
            (∀ j : Fin n, j.val < t + 1 → allow j (z.val.testBit j.val) = true) ∧
            ∀ i : Fin m, i.val < t + 1 → table i (fun _ => z.val.testBit i.val) = true)).card ≤ 2 ^ (t + 1) := by
          have := Finset.card_filter_le (Finset.univ : Finset (Fin (2 ^ (t + 1))))
            (fun z => (∀ j : Fin n, j.val < t + 1 → allow j (z.val.testBit j.val) = true) ∧
              ∀ i : Fin m, i.val < t + 1 → table i (fun _ => z.val.testBit i.val) = true)
          simpa using this
        have hpow_le : 2 ^ (t + 1) ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) ht
        have hlt2 : 2 ^ n < 2 ^ (n + 1) := Nat.pow_lt_pow_right (by omega) (by omega)
        omega
  rcases hloop n (le_refl n) with ⟨_, hlen_g, hgg, hlen_c, hws_c, hval⟩
  have he0 : 0 + (m + 0 - n) = 0 := by omega
  dsimp only [buildD0]
  refine ⟨hgg, ?_, hlen_c, hws_c, ?_⟩
  · rw [he0]; simp only [Nat.pow_zero, mul_one]; nlinarith
  · intro table allow
    rw [hval table allow]
    congr 1
    ext z
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hmod_eq : ∀ (i : Fin m) (p : Fin (w + 1)), (i.val + p.val) % n = i.val := by
      intro i p
      have hw_or : w = 0 ∨ n = 1 := by omega
      rcases hw_or with hw0 | hn1
      · have hp0 : p.val = 0 := by omega
        rw [hp0, Nat.add_zero, Nat.mod_eq_of_lt (by omega)]
      · have hi0 : i.val = 0 := by omega
        rw [hn1, hi0]; simp [Nat.mod_one]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨fun j => h1 j j.isLt, fun i => ?_⟩
      have hfeq : (fun p : Fin (w + 1) => z.val.testBit ((i.val + p.val) % n)) =
          (fun _ => z.val.testBit i.val) := by
        funext p; rw [hmod_eq i p]
      rw [hfeq]; exact h2 i (by omega)
    · rintro ⟨h1, h2⟩
      refine ⟨fun j _ => h1 j, fun i _ => ?_⟩
      have hfeq : (fun _ : Fin (w + 1) => z.val.testBit i.val) =
          (fun p : Fin (w + 1) => z.val.testBit ((i.val + p.val) % n)) := by
        funext p; rw [hmod_eq i p]
      rw [hfeq]; exact h2 i

private theorem buildInitFlags_spec {n m w d : Nat} (hn : 0 < n) (hm : 0 < m) (hd : d < n)
    {gs : List Gate} {wTrue : Nat}
    (hg : GoodGates (m * 2 ^ (w + 1) + 2 * n) gs)
    (hwt : wTrue < m * 2 ^ (w + 1) + 2 * n + gs.length) (K : Nat) :
    let inputs := m * 2 ^ (w + 1) + 2 * n
    let r := buildInitFlags inputs m w d wTrue gs K
    Extends gs r.1 ∧ r.1.length = gs.length + K * d ∧ GoodGates inputs r.1 ∧
    (∀ h < K, r.2 h < inputs + r.1.length) ∧
    ∀ (table : Fin m → (Fin (w + 1) → Bool) → Bool) (allow : Fin n → Bool → Bool),
      let tableInputs := m * 2 ^ (w + 1)
      let wiresIn := List.ofFn (fun a : Fin inputs =>
        if a.val < tableInputs then
          table ⟨(a.val / 2 ^ (w + 1)) % m, Nat.mod_lt _ hm⟩
            (fun b => (a.val % 2 ^ (w + 1)).testBit b.val)
        else
          let t := a.val - tableInputs
          allow ⟨(t / 2) % n, Nat.mod_lt _ hn⟩ (decide (t % 2 = 1)))
      wireVal wiresIn gs wTrue = true →
      ∀ h < K, wireVal wiresIn r.1 (r.2 h) = true ↔
        ∀ j : Fin n, j.val < d → allow j (h.testBit j.val) = true := by
  let inputs := m * 2 ^ (w + 1) + 2 * n
  induction K with
  | zero =>
    refine ⟨Extends_refl gs, by simp [buildInitFlags], hg, fun _ h => by omega,
      fun _ _ _ _ h => by omega⟩
  | succ K ih =>
    rcases ih with ⟨he1, hl1, hg1, hw1, hv1⟩
    simp only [buildInitFlags]
    let ws := (List.range d).map (fun j => allowWire m w j (K.testBit j))
    have hws_lt : ∀ u ∈ ws, u < inputs + (buildInitFlags inputs m w d wTrue gs K).1.length := by
      intro u hu
      simp only [ws, List.mem_map, List.mem_range] at hu
      rcases hu with ⟨j, hj, rfl⟩
      have := allowWire_lt (n := n) (m := m) (w := w) (j := j) (by omega) (K.testBit j)
      dsimp only [inputs]; omega
    have h2 := emitAndList_spec (acc := wTrue) hg1 (by have := Extends_len he1; omega) hws_lt
    rcases h2 with ⟨he2, hl2, hg2, hw2, hv2⟩
    refine ⟨Extends_trans he1 he2, by rw [hl2, hl1]; simp [ws]; ring, hg2, ?_, ?_⟩
    · intro h hh
      by_cases heq : h = K
      · subst heq; simp only [↓reduceIte]; exact hw2
      · simp only [heq, ↓reduceIte]
        exact Nat.lt_of_lt_of_le (hw1 h (by omega)) (Nat.add_le_add_left (Extends_len he2) _)
    · intro table allow hwt_v h hh
      let tableInputs := m * 2 ^ (w + 1)
      let wiresIn := List.ofFn (fun a : Fin inputs =>
        if a.val < tableInputs then
          table ⟨(a.val / 2 ^ (w + 1)) % m, Nat.mod_lt _ hm⟩
            (fun b => (a.val % 2 ^ (w + 1)).testBit b.val)
        else
          let t := a.val - tableInputs
          allow ⟨(t / 2) % n, Nat.mod_lt _ hn⟩ (decide (t % 2 = 1)))
      have hlen_x : wiresIn.length = inputs := by simp [wiresIn]
      by_cases heq : h = K
      · subst heq
        simp only [↓reduceIte]
        have hwt1 : wireVal wiresIn (buildInitFlags inputs m w d wTrue gs h).1 wTrue = true := by
          rw [wireVal_extends he1 (by rw [List.length_ofFn]; exact hwt), hwt_v]
        rw [hv2 wiresIn hlen_x, hwt1, Bool.true_and, List.all_eq_true]
        constructor
        · intro hall j hj
          have hmem : allowWire m w j.val (h.testBit j.val) ∈ ws := by
            simp only [ws, List.mem_map, List.mem_range]; exact ⟨j.val, hj, rfl⟩
          have hv := hall _ hmem
          rw [wireVal_allowWire hn hm j.isLt (h.testBit j.val) table allow] at hv
          exact hv
        · intro hall u hu
          simp only [ws, List.mem_map, List.mem_range] at hu
          rcases hu with ⟨j, hj, rfl⟩
          rw [wireVal_allowWire hn hm (by omega) (h.testBit j) table allow]
          exact hall ⟨j, by omega⟩ hj
      · simp only [heq, ↓reduceIte]
        have hw_prev := hw1 h (by omega)
        rw [wireVal_extends he2 (by rw [List.length_ofFn]; exact hw_prev)]
        exact hv1 table allow hwt_v h (by omega)

private def prefCount (n m w d e : Nat)
    (table : Fin m → (Fin (w + 1) → Bool) → Bool)
    (allow : Fin n → Bool → Bool) (t α h : Nat) : Nat :=
  (Finset.univ.filter (fun z : Fin (2 ^ t) =>
    (∀ j < e, z.val.testBit j = α.testBit j) ∧
    (∀ j < d, z.val.testBit (t - d + j) = h.testBit j) ∧
    (∀ j : Fin n, j.val < t → allow j (z.val.testBit j.val) = true) ∧
    (∀ i : Fin m, i.val + d < t →
      table i (fun p => z.val.testBit ((i.val + p.val) % n)) = true))).card

private theorem dp_step_comb {n m w d e t α h' : Nat}
    (hn : 0 < n) (hd_pos : 0 < d) (hd_eq : d = min w (n - 1))
    (he_le_d : e ≤ d) (ht1 : d ≤ t) (ht2 : t < n)
    (table : Fin m → (Fin (w + 1) → Bool) → Bool) (allow : Fin n → Bool → Bool) :
    let b := h'.testBit (d - 1)
    let h0 := (2 * h') % 2 ^ d
    let h1 := h0 + 1
    prefCount n m w d e table allow (t + 1) α h' =
      (if (if htm : t - d < m then allow ⟨t, ht2⟩ b && table ⟨t - d, htm⟩ (fun p => (2 * h' + false.toNat).testBit (p.val % n))
           else allow ⟨t, ht2⟩ b) then prefCount n m w d e table allow t α h0 else 0) +
      (if (if htm : t - d < m then allow ⟨t, ht2⟩ b && table ⟨t - d, htm⟩ (fun p => (2 * h' + true.toNat).testBit (p.val % n))
           else allow ⟨t, ht2⟩ b) then prefCount n m w d e table allow t α h1 else 0) := by
  intro b h0 h1
  have hwin_idx : ∀ p : Fin (w + 1),
      p.val % n ≤ d ∧ ((t - d) + p.val) % n = (t - d) + (p.val % n) := by
    intro p
    by_cases hwn : w ≤ n - 1
    · have hdw : d = w := by omega
      have hpn : p.val < n := by omega
      rw [Nat.mod_eq_of_lt hpn, Nat.mod_eq_of_lt (by omega)]
      exact ⟨by omega, rfl⟩
    · have hdn : d = n - 1 := by omega
      have htd : t - d = 0 := by omega
      rw [htd, Nat.zero_add, Nat.zero_add]
      have hlt := Nat.mod_lt p.val hn
      exact ⟨by omega, rfl⟩
  let P1 : Fin (2 ^ (t + 1)) → Prop := fun z =>
    (∀ j < e, z.val.testBit j = α.testBit j) ∧
    (∀ j < d, z.val.testBit (t + 1 - d + j) = h'.testBit j) ∧
    (∀ j : Fin n, j.val < t + 1 → allow j (z.val.testBit j.val) = true) ∧
    (∀ i : Fin m, i.val + d < t + 1 → table i (fun p => z.val.testBit ((i.val + p.val) % n)) = true)
  let ok : Bool → Bool := fun c =>
    if htm : t - d < m then allow ⟨t, ht2⟩ b && table ⟨t - d, htm⟩ (fun p => (2 * h' + c.toNat).testBit (p.val % n))
    else allow ⟨t, ht2⟩ b
  have hpart : prefCount n m w d e table allow (t + 1) α h' =
      (Finset.univ.filter (fun z : Fin (2 ^ (t + 1)) => P1 z ∧ z.val.testBit (t - d) = false)).card +
      (Finset.univ.filter (fun z : Fin (2 ^ (t + 1)) => P1 z ∧ z.val.testBit (t - d) = true)).card := by
    rw [← Finset.card_union_of_disjoint]
    · unfold prefCount; congr 1; ext z
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, P1]
      cases z.val.testBit (t - d) <;> simp
    · rw [Finset.disjoint_left]; intro z hz1 hz2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz1 hz2
      rw [hz1.2] at hz2; cases hz2.2
  have hhc_bit : ∀ (c : Bool) (j : Nat), j < d →
      ((2 * h') % 2 ^ d + c.toNat).testBit j = if j = 0 then c else h'.testBit (j - 1) := by
    intro c j hj
    have hmod_eq : ((2 * h') % 2 ^ d + c.toNat) = (2 * h' + c.toNat) % 2 ^ d := by
      have h2d : 2 ∣ 2 ^ d := by
        have : d = (d - 1) + 1 := by omega
        rw [this, Nat.pow_succ]; exact dvd_mul_left 2 _
      have hev : (2 * h') % 2 ^ d % 2 = 0 := by
        rcases h2d with ⟨q, hq⟩
        have hmul : 2 * (q * (2 * h' / 2 ^ d)) + (2 * h') % 2 ^ d = 2 * h' := by
          rw [← mul_assoc, ← hq]; exact Nat.div_add_mod (2 * h') (2 ^ d)
        omega
      have hlt : (2 * h') % 2 ^ d + c.toNat < 2 ^ d := by
        have := Nat.mod_lt (2 * h') (Nat.two_pow_pos d)
        cases c <;> (simp only [Bool.toNat_false, Bool.toNat_true]; omega)
      rw [← Nat.mod_eq_of_lt hlt, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    rw [hmod_eq, Nat.testBit_mod_two_pow, decide_eq_true hj, Bool.true_and, testBit_two_mul_add_bool]
  have hbr : ∀ c : Bool,
      (Finset.univ.filter (fun z : Fin (2 ^ (t + 1)) => P1 z ∧ z.val.testBit (t - d) = c)).card =
        if ok c then prefCount n m w d e table allow t α (h0 + c.toNat) else 0 := by
    intro c
    have hwin_z : ∀ z : Fin (2 ^ (t + 1)), P1 z → z.val.testBit (t - d) = c →
        ∀ p : Fin (w + 1), z.val.testBit (((t - d) + p.val) % n) = (2 * h' + c.toNat).testBit (p.val % n) := by
      intro z hz hzc p
      have hw := hwin_idx p
      rw [hw.2, testBit_two_mul_add_bool]
      by_cases hr0 : p.val % n = 0
      · simp [hr0, hzc]
      · simp only [hr0, ↓reduceIte]
        have hidx : t - d + p.val % n = t + 1 - d + (p.val % n - 1) := by omega
        rw [hidx, hz.2.1 (p.val % n - 1) (by omega)]
    cases hok : ok c
    · simp only [Bool.false_eq_true, ↓reduceIte, Finset.card_eq_zero]
      rw [Finset.eq_empty_iff_forall_notMem]
      intro z hz
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
      rcases hz with ⟨hz, hzc⟩
      have hzt : z.val.testBit t = b := by
        have := hz.2.1 (d - 1) (by omega)
        have hidx : t + 1 - d + (d - 1) = t := by omega
        rw [hidx] at this; exact this
      have ha := hz.2.2.1 ⟨t, ht2⟩ (Nat.lt_succ_self t)
      rw [hzt] at ha
      by_cases htm : t - d < m
      · have htb := hz.2.2.2 ⟨t - d, htm⟩ (by dsimp; omega)
        have hfeq : (fun p : Fin (w + 1) => z.val.testBit ((t - d + p.val) % n)) =
            (fun p => (2 * h' + c.toNat).testBit (p.val % n)) := funext (hwin_z z hz hzc)
        rw [hfeq] at htb
        simp [ok, htm, ha, htb] at hok
      · simp [ok, htm, ha] at hok
    · simp only [↓reduceIte]
      unfold prefCount
      apply Finset.card_bij (fun z _ => ⟨z.val % 2 ^ t, Nat.mod_lt _ (Nat.two_pow_pos t)⟩)
      · intro z hz
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
        refine ⟨fun j hj => ?_, fun j hj => ?_, fun j hj => ?_, fun i hi => ?_⟩
        · rw [Nat.testBit_mod_two_pow, decide_eq_true (by omega), Bool.true_and]; exact hz.1.1 j hj
        · rw [Nat.testBit_mod_two_pow, decide_eq_true (by omega), Bool.true_and, hhc_bit c j hj]
          by_cases hj0 : j = 0
          · subst hj0; simpa using hz.2
          · simp only [hj0, ↓reduceIte]
            have hidx : t - d + j = t + 1 - d + (j - 1) := by omega
            rw [hidx]; exact hz.1.2.1 (j - 1) (by omega)
        · rw [Nat.testBit_mod_two_pow, decide_eq_true hj, Bool.true_and]; exact hz.1.2.2.1 j (by omega)
        · have hfeq : (fun p : Fin (w + 1) => (z.val % 2 ^ t).testBit ((i.val + p.val) % n)) =
              (fun p => z.val.testBit ((i.val + p.val) % n)) := by
            funext p
            have hlt_t : (i.val + p.val) % n < t := by
              by_cases hwn : w ≤ n - 1
              · have : d = w := by omega
                rw [Nat.mod_eq_of_lt (by omega)]; omega
              · omega
            rw [Nat.testBit_mod_two_pow, decide_eq_true hlt_t, Bool.true_and]
          rw [hfeq]; exact hz.1.2.2.2 i (by omega)
      · intro z1 hz1 z2 hz2 heq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz1 hz2
        have hmod : z1.val % 2 ^ t = z2.val % 2 ^ t := congrArg Fin.val heq
        apply Fin.ext; apply Nat.eq_of_testBit_eq; intro j
        by_cases hj : j < t
        · have h1 := congrArg (fun x => x.testBit j) hmod
          simpa [Nat.testBit_mod_two_pow, hj] using h1
        · by_cases hj2 : j = t
          · rw [hj2]
            have h1 := hz1.1.2.1 (d - 1) (by omega)
            have h2 := hz2.1.2.1 (d - 1) (by omega)
            have hidx : t + 1 - d + (d - 1) = t := by omega
            rw [hidx] at h1 h2; rw [h1, h2]
          · rw [testBit_false_of_ge z1.isLt (by omega), testBit_false_of_ge z2.isLt (by omega)]
      · intro z0 hz0
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz0
        have hz_lt : z0.val + b.toNat * 2 ^ t < 2 ^ (t + 1) := by
          have hb : b.toNat ≤ 1 := by cases b <;> simp
          have : 2 ^ (t + 1) = 2 ^ t + 2 ^ t := by rw [Nat.pow_succ]; omega
          have := z0.isLt; nlinarith
        refine ⟨⟨z0.val + b.toNat * 2 ^ t, hz_lt⟩, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          have hz_c : (z0.val + b.toNat * 2 ^ t).testBit (t - d) = c := by
            have hlt_td : t - d < t := by omega
            rw [testBit_add_bool_mul_pow z0.isLt b (t - d)]
            simp only [hlt_td, ↓reduceIte]
            have h0b := hz0.2.1 0 (by omega)
            rw [Nat.add_zero, hhc_bit c 0 (by omega)] at h0b
            simpa using h0b
          have hz_h' : ∀ j < d, (z0.val + b.toNat * 2 ^ t).testBit (t + 1 - d + j) = h'.testBit j := by
            intro j hj
            rw [testBit_add_bool_mul_pow z0.isLt b (t + 1 - d + j)]
            by_cases hlt : t + 1 - d + j < t
            · simp only [hlt, ↓reduceIte]
              have hidx : t + 1 - d + j = t - d + (j + 1) := by omega
              rw [hidx, hz0.2.1 (j + 1) (by omega), hhc_bit c (j + 1) (by omega)]
              simp
            · have hjeq : j = d - 1 := by omega
              have hteq : t + 1 - d + j = t := by omega
              simp only [hlt, ↓reduceIte]
              simp only [hteq, ↓reduceIte]
              rw [hjeq]
          refine ⟨⟨fun j hj => ?_, hz_h', fun j hj => ?_, fun i hi => ?_⟩, hz_c⟩
          · have hj_t : j < t := by omega
            rw [testBit_add_bool_mul_pow z0.isLt b j]; simp only [hj_t, ↓reduceIte]; exact hz0.1 j hj
          · rw [testBit_add_bool_mul_pow z0.isLt b j.val]
            by_cases hlt : j.val < t
            · simp only [hlt, ↓reduceIte]; exact hz0.2.2.1 j hlt
            · have hjeq : j.val = t := by omega
              have hjfin : j = ⟨t, ht2⟩ := Fin.ext hjeq
              simp only [hlt, ↓reduceIte]
              simp only [hjeq, ↓reduceIte]
              rw [hjfin]
              by_cases htm : t - d < m
              · simp [ok, htm] at hok; exact hok.1
              · simp [ok, htm] at hok; exact hok
          · by_cases hlt : i.val + d < t
            · have hfeq : (fun p : Fin (w + 1) => (z0.val + b.toNat * 2 ^ t).testBit ((i.val + p.val) % n)) =
                  (fun p => z0.val.testBit ((i.val + p.val) % n)) := by
                funext p
                have hlt_t : (i.val + p.val) % n < t := by
                  by_cases hwn : w ≤ n - 1
                  · have : d = w := by omega
                    rw [Nat.mod_eq_of_lt (by omega)]; omega
                  · omega
                rw [testBit_add_bool_mul_pow z0.isLt b ((i.val + p.val) % n)]
                simp only [hlt_t, ↓reduceIte]
              rw [hfeq]; exact hz0.2.2.2 i hlt
            · have hieq : i.val = t - d := by omega
              have htm : t - d < m := by omega
              have hifin : i = ⟨t - d, htm⟩ := Fin.ext hieq
              have hfeq : (fun p : Fin (w + 1) => (z0.val + b.toNat * 2 ^ t).testBit ((i.val + p.val) % n)) =
                  (fun p => (2 * h' + c.toNat).testBit (p.val % n)) := by
                funext p
                have hw := hwin_idx p
                rw [hieq, hw.2, testBit_two_mul_add_bool]
                by_cases hr0 : p.val % n = 0
                · simp [hr0, hz_c]
                · simp only [hr0, ↓reduceIte]
                  have hidx : t - d + p.val % n = t + 1 - d + (p.val % n - 1) := by omega
                  rw [hidx, hz_h' (p.val % n - 1) (by omega)]
              rw [hfeq, hifin]
              simp [ok, htm] at hok; exact hok.2
        · apply Fin.ext; dsimp only
          rw [mul_comm b.toNat (2 ^ t), Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt z0.isLt]
  have h0c : h0 + false.toNat = h0 := rfl
  have h1c : h0 + true.toNat = h1 := rfl
  rw [hpart, hbr false, hbr true, h0c, h1c]

private theorem dpos_size_coeff (n : Nat) :
    n + n * (2 + 11 * (n + 1)) + (2 * n + 1) + 9 * (n + 1) ≤ 16 * (n + 1) ^ 2 := by
  nlinarith

set_option maxHeartbeats 1000000 in
private theorem buildDPos_spec {n m w : Nat} (hn : 0 < n) (hm : 0 < m) (hmn : m ≤ n)
    (hd_pos : 0 < min w (n - 1)) :
    let tableInputs := m * 2 ^ (w + 1)
    let inputs := tableInputs + 2 * n
    let d := min w (n - 1)
    let r := buildDPos n m w
    GoodGates inputs r.1 ∧
    r.1.length ≤ 16 * (n + 1) ^ 2 * 2 ^ (d + (m + d - n)) + 2 ∧
    r.2.length = n + 1 ∧ (∀ w' ∈ r.2, w' < inputs + r.1.length) ∧
    ∀ (table : Fin m → (Fin (w + 1) → Bool) → Bool) (allow : Fin n → Bool → Bool),
      let wiresIn := List.ofFn (fun a : Fin inputs =>
        if a.val < tableInputs then
          table ⟨(a.val / 2 ^ (w + 1)) % m, Nat.mod_lt _ hm⟩
            (fun b => (a.val % 2 ^ (w + 1)).testBit b.val)
        else
          let t := a.val - tableInputs
          allow ⟨(t / 2) % n, Nat.mod_lt _ hn⟩ (decide (t % 2 = 1)))
      let sols := Finset.univ.filter (fun z : Fin (2 ^ n) =>
        (∀ j : Fin n, allow j (z.val.testBit j.val) = true) ∧
        ∀ i : Fin m, table i (fun p => z.val.testBit ((i.val + p.val) % n)) = true)
      decodeNum wiresIn r.1 r.2 = sols.card := by
  intro tableInputs inputs d
  have hinputs : inputs = m * 2 ^ (w + 1) + 2 * n := rfl
  set e := m + d - n
  have hd_lt_n : d < n := by omega
  have he_le_d : e ≤ d := by omega
  have he_le_n : e ≤ n := by omega
  let rF := addFalse inputs []
  let rT := addTrue inputs rF.1
  have hF := addFalse_spec (GoodGates_nil inputs)
  have hT := addTrue_spec hF.2.2.1
  have hFLen : rF.1.length = 1 := hF.2.1
  have hTLen : rT.1.length = 2 := by rw [show rT.1.length = rF.1.length + 1 from hT.2.1, hFLen]
  have hFT : Extends rF.1 rT.1 := hT.1
  have hwf_F : rF.2 < inputs + rF.1.length := hF.2.2.2.1
  have hwt_T : rT.2 < inputs + rT.1.length := hT.2.2.2.1
  have hInit := buildInitFlags_spec hn hm hd_lt_n hT.2.2.1 hT.2.2.2.1 (2 ^ d)
  set rInit := buildInitFlags inputs m w d rT.2 rT.1 (2 ^ d)
  have hInitLen : rInit.1.length = 2 + 2 ^ d * d := by rw [hInit.2.1, hTLen]
  let zeroCnt := List.replicate (n + 1) rF.2
  let initTable : Nat → Nat → List Nat := fun α h =>
    if h % 2 ^ e = α then rInit.2 h :: List.replicate n rF.2 else zeroCnt
  let pairs := allPairs e d
  have hpairs_len : pairs.length = 2 ^ (d + e) := allPairs_len e d
  have h2d_le : 2 ^ d ≤ 2 ^ (d + e) := Nat.pow_le_pow_right (by omega) (by omega)

  let prefCount' := prefCount n m w d e

  have hstepLoop_spec : ∀ (t : Nat), d ≤ t → t < n →
      ∀ (gs : List Gate) (prevCnt : Nat → Nat → List Nat),
        Extends rInit.1 gs → GoodGates inputs gs →
        (∀ α < 2 ^ e, ∀ h < 2 ^ d, (prevCnt α h).length = n + 1 ∧ ∀ u ∈ prevCnt α h, u < inputs + gs.length) →
        ∀ (L : List (Nat × Nat)), L.Nodup → (∀ p ∈ L, p.1 < 2 ^ e ∧ p.2 < 2 ^ d) →
          let res := buildDPStepLoop inputs n m w d rF.2 t prevCnt gs L
          Extends gs res.1 ∧
          res.1.length ≤ gs.length + L.length * (2 + 11 * (n + 1)) ∧
          GoodGates inputs res.1 ∧
          (∀ p ∈ L, (res.2 p.1 p.2).length = n + 1 ∧ ∀ u ∈ res.2 p.1 p.2, u < inputs + res.1.length) ∧
          ∀ (table : Fin m → (Fin (w + 1) → Bool) → Bool) (allow : Fin n → Bool → Bool),
            let wiresIn := List.ofFn (fun a : Fin inputs =>
              if a.val < tableInputs then
                table ⟨(a.val / 2 ^ (w + 1)) % m, Nat.mod_lt _ hm⟩
                  (fun b => (a.val % 2 ^ (w + 1)).testBit b.val)
              else
                let t' := a.val - tableInputs
                allow ⟨(t' / 2) % n, Nat.mod_lt _ hn⟩ (decide (t' % 2 = 1)))
            (∀ α < 2 ^ e, ∀ h < 2 ^ d, decodeNum wiresIn gs (prevCnt α h) = prefCount' table allow t α h) →
            ∀ p ∈ L, decodeNum wiresIn res.1 (res.2 p.1 p.2) = prefCount' table allow (t + 1) p.1 p.2 := by
    intro t ht1 ht2 gs prevCnt hExtInit hgg hprev L
    induction L generalizing gs with
    | nil =>
      intro _ _
      refine ⟨Extends_refl gs, by simp [buildDPStepLoop], hgg, fun _ h => (by cases h),
        fun _ _ _ _ h => (by cases h)⟩
    | cons p rest ih =>
      intro hnd hmem
      rcases p with ⟨α, h'⟩
      rw [List.nodup_cons] at hnd
      have hp_b := hmem (α, h') (List.mem_cons_self ..)
      dsimp only at hp_b
      have hrest_b : ∀ q ∈ rest, q.1 < 2 ^ e ∧ q.2 < 2 ^ d := fun q hq => hmem q (List.mem_cons_of_mem _ hq)
      simp only [buildDPStepLoop]
      set b := h'.testBit (d - 1)
      set h0 := (2 * h') % 2 ^ d
      set h1 := h0 + 1
      have hh0_lt : h0 < 2 ^ d := Nat.mod_lt _ (Nat.two_pow_pos d)
      have hh1_lt : h1 < 2 ^ d := by
        have h2d : 2 ∣ 2 ^ d := by
          have : d = (d - 1) + 1 := by omega
          rw [this, Nat.pow_succ]; exact dvd_mul_left 2 _
        have heven : h0 % 2 = 0 := by
          rcases h2d with ⟨q, hq⟩
          have hdiv := Nat.div_add_mod (2 * h') (2 ^ d)
          have hmul : 2 * (q * (2 * h' / 2 ^ d)) + h0 = 2 * h' := by
            dsimp only [h0]; rw [← mul_assoc, ← hq]; exact hdiv
          omega
        omega
      have hwf_gs : rF.2 < inputs + gs.length := by
        have := Extends_len hFT; have := Extends_len hInit.1; have := Extends_len hExtInit; omega

      have hFlags :
          let rFls : List Gate × Nat × Nat :=
            if t - d < m then
              let r0 := addAnd inputs gs (allowWire m w t b) (tableWire w (t - d) (dpWindowPat n w h' false))
              let r1 := addAnd inputs r0.1 (allowWire m w t b) (tableWire w (t - d) (dpWindowPat n w h' true))
              (r1.1, r0.2, r1.2)
            else
              (gs, allowWire m w t b, allowWire m w t b)
          Extends gs rFls.1 ∧ rFls.1.length ≤ gs.length + 2 ∧ GoodGates inputs rFls.1 ∧
          rFls.2.1 < inputs + rFls.1.length ∧ rFls.2.2 < inputs + rFls.1.length ∧
          ∀ (table : Fin m → (Fin (w + 1) → Bool) → Bool) (allow : Fin n → Bool → Bool),
            let wiresIn := List.ofFn (fun a : Fin inputs =>
              if a.val < tableInputs then
                table ⟨(a.val / 2 ^ (w + 1)) % m, Nat.mod_lt _ hm⟩
                  (fun b => (a.val % 2 ^ (w + 1)).testBit b.val)
              else
                let t' := a.val - tableInputs
                allow ⟨(t' / 2) % n, Nat.mod_lt _ hn⟩ (decide (t' % 2 = 1)))
            wireVal wiresIn rFls.1 rFls.2.1 =
              (if htm : t - d < m then allow ⟨t, ht2⟩ b && table ⟨t - d, htm⟩ (fun p => (2 * h' + false.toNat).testBit (p.val % n))
               else allow ⟨t, ht2⟩ b) ∧
            wireVal wiresIn rFls.1 rFls.2.2 =
              (if htm : t - d < m then allow ⟨t, ht2⟩ b && table ⟨t - d, htm⟩ (fun p => (2 * h' + true.toNat).testBit (p.val % n))
               else allow ⟨t, ht2⟩ b) := by
        by_cases htm : t - d < m
        · simp only [htm, ↓reduceIte, ↓reduceDIte]
          have ha_lt : allowWire m w t b < inputs + gs.length := by
            have := allowWire_lt (n := n) (m := m) (w := w) (j := t) ht2 b; rw [hinputs]; omega
          have ht0_lt : tableWire w (t - d) (dpWindowPat n w h' false) < inputs + gs.length := by
            have := tableWire_lt (n := n) (m := m) (w := w) (i := t - d) (pat := dpWindowPat n w h' false) htm (packBits_lt (w + 1) _); rw [hinputs]; omega
          have ht1_lt : tableWire w (t - d) (dpWindowPat n w h' true) < inputs + gs.length := by
            have := tableWire_lt (n := n) (m := m) (w := w) (i := t - d) (pat := dpWindowPat n w h' true) htm (packBits_lt (w + 1) _); rw [hinputs]; omega
          have hr0 := addAnd_spec hgg ha_lt ht0_lt
          rcases hr0 with ⟨he0, hl0, hg0, hw0, hv0⟩
          have hr1 := addAnd_spec (a := allowWire m w t b) (b := tableWire w (t - d) (dpWindowPat n w h' true))
            hg0 (by omega) (by omega)
          rcases hr1 with ⟨he1, hl1, hg1, hw1, hv1⟩
          refine ⟨Extends_trans he0 he1, by omega, hg1, by omega, hw1, ?_⟩
          intro table allow
          let wiresIn := List.ofFn (fun a : Fin inputs =>
            if a.val < tableInputs then
              table ⟨(a.val / 2 ^ (w + 1)) % m, Nat.mod_lt _ hm⟩
                (fun b => (a.val % 2 ^ (w + 1)).testBit b.val)
            else
              let t' := a.val - tableInputs
              allow ⟨(t' / 2) % n, Nat.mod_lt _ hn⟩ (decide (t' % 2 = 1)))
          have hlen_x : wiresIn.length = inputs := by simp [wiresIn]
          have hp0 : (fun p : Fin (w + 1) => (dpWindowPat n w h' false).testBit p.val) =
              (fun p => (2 * h' + false.toNat).testBit (p.val % n)) := by
            funext p; unfold dpWindowPat; rw [packBits_testBit]; simp [p.isLt]
          have hp1 : (fun p : Fin (w + 1) => (dpWindowPat n w h' true).testBit p.val) =
              (fun p => (2 * h' + true.toNat).testBit (p.val % n)) := by
            funext p; unfold dpWindowPat; rw [packBits_testBit]; simp [p.isLt]
          constructor
          · rw [wireVal_extends he1 (by rw [List.length_ofFn]; exact hw0), hv0 wiresIn hlen_x,
                wireVal_allowWire hn hm ht2 b table allow,
                wireVal_tableWire hn hm htm (pat := dpWindowPat n w h' false) (packBits_lt (w + 1) _) table allow, hp0]
          · rw [hv1 wiresIn hlen_x,
                wireVal_allowWire hn hm ht2 b table allow,
                wireVal_tableWire hn hm htm (pat := dpWindowPat n w h' true) (packBits_lt (w + 1) _) table allow, hp1]
        · simp only [htm, ↓reduceIte, ↓reduceDIte]
          have ha_lt : allowWire m w t b < inputs + gs.length := by
            have := allowWire_lt (n := n) (m := m) (w := w) (j := t) ht2 b; rw [hinputs]; omega
          refine ⟨Extends_refl gs, by omega, hgg, ha_lt, ha_lt, ?_⟩
          intro table allow
          exact ⟨wireVal_allowWire hn hm ht2 b table allow gs, wireVal_allowWire hn hm ht2 b table allow gs⟩
      set rFls : List Gate × Nat × Nat :=
        if t - d < m then
          let r0 := addAnd inputs gs (allowWire m w t b) (tableWire w (t - d) (dpWindowPat n w h' false))
          let r1 := addAnd inputs r0.1 (allowWire m w t b) (tableWire w (t - d) (dpWindowPat n w h' true))
          (r1.1, r0.2, r1.2)
        else
          (gs, allowWire m w t b, allowWire m w t b)
      rcases hFlags with ⟨heF, hlF, hgF, hf0_lt, hf1_lt, hvF⟩
      have hcnt0 := hprev α hp_b.1 h0 hh0_lt
      have hcnt1 := hprev α hp_b.1 h1 hh1_lt
      have hcnt0' : ∀ u ∈ prevCnt α h0, u < inputs + rFls.1.length := fun u hu => by
        have := hcnt0.2 u hu; have := Extends_len heF; omega
      have hcnt1' : ∀ u ∈ prevCnt α h1, u < inputs + rFls.1.length := fun u hu => by
        have := hcnt1.2 u hu; have := Extends_len heF; omega
      have hwf_F : rF.2 < inputs + rFls.1.length := by have := Extends_len heF; omega
      have hMA := emitMaskAdd_spec hgF hwf_F hf0_lt hf1_lt (by omega) hcnt0' hcnt1'
      set rAdd := emitMaskAdd inputs rFls.1 rF.2 rFls.2.1 (prevCnt α h0) rFls.2.2 (prevCnt α h1)
      rcases hMA with ⟨heMA, hlMA, hgMA, hlenMA, hwsMA, hvMA⟩
      have hprev_ext : ∀ α' < 2 ^ e, ∀ h'' < 2 ^ d,
          (prevCnt α' h'').length = n + 1 ∧ ∀ u ∈ prevCnt α' h'', u < inputs + rAdd.1.length := by
        intro α' hα' h'' hh''
        have hp := hprev α' hα' h'' hh''
        exact ⟨hp.1, fun u hu => by have := hp.2 u hu; have := Extends_len heF; have := Extends_len heMA; omega⟩
      have hRest := ih rAdd.1 (Extends_trans hExtInit (Extends_trans heF heMA)) hgMA hprev_ext hnd.2 hrest_b
      set rRest := buildDPStepLoop inputs n m w d rF.2 t prevCnt rAdd.1 rest
      rcases hRest with ⟨heR, hlR, hgR, hrestW, hrestV⟩
      refine ⟨Extends_trans heF (Extends_trans heMA heR),
        by simp only [List.length_cons]; rw [hcnt0.1] at hlMA; nlinarith, hgR, ?_, ?_⟩
      · intro q hq
        rcases List.mem_cons.mp hq with rfl | hqr
        · simp only [and_self, ↓reduceIte]
          exact ⟨by omega, fun u hu => by have := hwsMA u hu; have := Extends_len heR; omega⟩
        · have hne : ¬ (q.1 = α ∧ q.2 = h') := by
            rintro ⟨h1q, h2q⟩
            apply hnd.1
            have : q = (α, h') := Prod.ext h1q h2q
            rwa [← this]
          simp only [hne, ↓reduceIte]
          exact hrestW q hqr
      · intro table allow hprev_val q hq
        let wiresIn := List.ofFn (fun a : Fin inputs =>
          if a.val < tableInputs then
            table ⟨(a.val / 2 ^ (w + 1)) % m, Nat.mod_lt _ hm⟩
              (fun b => (a.val % 2 ^ (w + 1)).testBit b.val)
          else
            let t' := a.val - tableInputs
            allow ⟨(t' / 2) % n, Nat.mod_lt _ hn⟩ (decide (t' % 2 = 1)))
        have hlen_x : wiresIn.length = inputs := by simp [wiresIn]
        rcases List.mem_cons.mp hq with rfl | hqr
        · simp only [and_self, ↓reduceIte]
          rw [decodeNum_extends heR (fun u hu => by rw [List.length_ofFn]; exact hwsMA u hu)]
          have hwf_v : wireVal wiresIn rFls.1 rF.2 = false := by
            rw [wireVal_extends (Extends_trans hFT (Extends_trans hInit.1 (Extends_trans hExtInit heF)))
              (by omega), hF.2.2.2.2 wiresIn hlen_x]
          rw [hvMA wiresIn hlen_x hwf_v, hcnt0.1,
              decodeNum_extends heF (fun u hu => by rw [List.length_ofFn]; exact hcnt0.2 u hu),
              decodeNum_extends heF (fun u hu => by rw [List.length_ofFn]; exact hcnt1.2 u hu),
              hprev_val α hp_b.1 h0 hh0_lt, hprev_val α hp_b.1 h1 hh1_lt,
              (hvF table allow).1, (hvF table allow).2]
          have hcomb := dp_step_comb (d := d) (e := e) (α := α) (h' := h') hn hd_pos rfl he_le_d ht1 ht2 table allow
          dsimp only [prefCount'] at hcomb ⊢
          rw [← hcomb]
          apply Nat.mod_eq_of_lt
          have hcard_le : prefCount n m w d e table allow (t + 1) α h' ≤ 2 ^ (t + 1) := by
            unfold prefCount
            exact le_trans (Finset.card_filter_le _ _) (by simp)
          have hpow_le : 2 ^ (t + 1) ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) (by omega)
          have hlt2 : 2 ^ n < 2 ^ (n + 1) := Nat.pow_lt_pow_right (by omega) (by omega)
          omega
        · have hne : ¬ (q.1 = α ∧ q.2 = h') := by
            rintro ⟨h1q, h2q⟩; apply hnd.1; have : q = (α, h') := Prod.ext h1q h2q; rwa [← this]
          simp only [hne, ↓reduceIte]
          apply hrestV table allow
          · intro α' hα' h'' hh''
            rw [decodeNum_extends (Extends_trans heF heMA)
              (fun u hu => by rw [List.length_ofFn]; exact (hprev α' hα' h'' hh'').2 u hu)]
            exact hprev_val α' hα' h'' hh''
          · exact hqr

  have hDP_ind : ∀ s, s ≤ n - d →
      let st := (List.range s).foldl
        (fun (st : List Gate × (Nat → Nat → List Nat)) stepIdx =>
          buildDPStepLoop inputs n m w d rF.2 (d + stepIdx) st.2 st.1 pairs)
        (rInit.1, initTable)
      Extends rInit.1 st.1 ∧
      st.1.length ≤ rInit.1.length + s * pairs.length * (2 + 11 * (n + 1)) ∧
      GoodGates inputs st.1 ∧
      (∀ α < 2 ^ e, ∀ h < 2 ^ d, (st.2 α h).length = n + 1 ∧ ∀ u ∈ st.2 α h, u < inputs + st.1.length) ∧
      ∀ (table : Fin m → (Fin (w + 1) → Bool) → Bool) (allow : Fin n → Bool → Bool),
        let wiresIn := List.ofFn (fun a : Fin inputs =>
          if a.val < tableInputs then
            table ⟨(a.val / 2 ^ (w + 1)) % m, Nat.mod_lt _ hm⟩
              (fun b => (a.val % 2 ^ (w + 1)).testBit b.val)
          else
            let t' := a.val - tableInputs
            allow ⟨(t' / 2) % n, Nat.mod_lt _ hn⟩ (decide (t' % 2 = 1)))
        ∀ α < 2 ^ e, ∀ h < 2 ^ d, decodeNum wiresIn st.1 (st.2 α h) = prefCount' table allow (d + s) α h := by
    intro s
    induction s with
    | zero =>
      intro _
      have hwf_init : rF.2 < inputs + rInit.1.length := by
        have := Extends_len hFT; have := Extends_len hInit.1; omega
      refine ⟨Extends_refl rInit.1, by simp, hInit.2.2.1, ?_, ?_⟩
      · intro α _ h hh
        simp only [List.range_zero, List.foldl_nil, initTable]
        split
        · refine ⟨by simp, fun u hu => ?_⟩
          simp only [List.mem_cons, List.mem_replicate] at hu
          rcases hu with rfl | ⟨_, rfl⟩
          · exact hInit.2.2.2.1 h hh
          · exact hwf_init
        · exact ⟨by simp [zeroCnt], fun u hu => by simp [zeroCnt] at hu; subst hu; exact hwf_init⟩
      · intro table allow wiresIn α hα h hh
        have hlen_x : wiresIn.length = inputs := by simp [wiresIn]
        have hwf_v : wireVal wiresIn rInit.1 rF.2 = false := by
          rw [wireVal_extends (Extends_trans hFT hInit.1) (by omega),
              hF.2.2.2.2 wiresIn hlen_x]
        have hwt_v : wireVal wiresIn rT.1 rT.2 = true := hT.2.2.2.2 wiresIn hlen_x
        simp only [List.range_zero, List.foldl_nil, Nat.add_zero, initTable]

        have hpc_d : prefCount' table allow d α h =
            if h % 2 ^ e = α then (wireVal wiresIn rInit.1 (rInit.2 h)).toNat else 0 := by
          unfold prefCount' prefCount
          have hiff := hInit.2.2.2.2 table allow hwt_v h hh
          by_cases hmod : h % 2 ^ e = α
          · simp only [hmod, ↓reduceIte]
            cases hv : wireVal wiresIn rInit.1 (rInit.2 h)
            · simp only [Bool.toNat_false, Finset.card_eq_zero]
              rw [Finset.eq_empty_iff_forall_notMem]
              intro z hz
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
              rcases hz with ⟨_, hz_h, hz_a, _⟩
              have hzeq : z.val = h := by
                apply Nat.eq_of_testBit_eq; intro j
                by_cases hj : j < d
                · have := hz_h j hj; simpa using this
                · rw [testBit_false_of_ge z.isLt (by omega), testBit_false_of_ge hh (by omega)]
              have hall : ∀ j : Fin n, j.val < d → allow j (h.testBit j.val) = true := by
                intro j hj; rw [← hzeq]; exact hz_a j hj
              have := hiff.mpr hall
              rw [hv] at this; cases this
            · simp only [Bool.toNat_true]
              have hall := hiff.mp hv
              have hsing : Finset.univ.filter (fun z : Fin (2 ^ d) =>
                  (∀ j < e, z.val.testBit j = α.testBit j) ∧
                  (∀ j < d, z.val.testBit (d - d + j) = h.testBit j) ∧
                  (∀ j : Fin n, j.val < d → allow j (z.val.testBit j.val) = true) ∧
                  (∀ i : Fin m, i.val + d < d → table i (fun p => z.val.testBit ((i.val + p.val) % n)) = true)) =
                  {⟨h, hh⟩} := by
                ext z; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
                constructor
                · rintro ⟨_, hz_h, _, _⟩
                  apply Fin.ext; apply Nat.eq_of_testBit_eq; intro j
                  by_cases hj : j < d
                  · have := hz_h j hj; simpa using this
                  · rw [testBit_false_of_ge z.isLt (by omega), testBit_false_of_ge hh (by omega)]
                · intro hzeq; subst hzeq
                  refine ⟨fun j hj => ?_, fun j _ => by simp, fun j hj => hall j hj, fun i hi => by omega⟩
                  rw [← hmod, Nat.testBit_mod_two_pow, decide_eq_true hj, Bool.true_and]
              rw [hsing, Finset.card_singleton]
          · simp only [hmod, ↓reduceIte, Finset.card_eq_zero]
            rw [Finset.eq_empty_iff_forall_notMem]
            intro z hz
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
            rcases hz with ⟨hz_α, hz_h, _, _⟩
            apply hmod
            apply Nat.eq_of_testBit_eq; intro j
            rw [Nat.testBit_mod_two_pow]
            by_cases hj : j < e
            · simp only [decide_eq_true hj, Bool.true_and]
              have h1 := hz_α j hj
              have h2 := hz_h j (by omega)
              simp only [Nat.sub_self, Nat.zero_add] at h2
              rw [← h2, h1]
            · simp only [decide_eq_false hj, Bool.false_and]
              exact (testBit_false_of_ge hα (by omega)).symm
        rw [hpc_d]
        by_cases hmod : h % 2 ^ e = α
        · simp [hmod, decodeNum, decodeNum_replicate_false hwf_v]
        · simp [hmod, zeroCnt, decodeNum_replicate_false hwf_v]
    | succ s ih =>
      intro hs
      rcases ih (by omega) with ⟨hext, hlen_g, hgg, hcnt, hval⟩
      set st := (List.range s).foldl
        (fun (st : List Gate × (Nat → Nat → List Nat)) stepIdx =>
          buildDPStepLoop inputs n m w d rF.2 (d + stepIdx) st.2 st.1 pairs)
        (rInit.1, initTable)
      have hfold : (List.range (s + 1)).foldl
          (fun (st : List Gate × (Nat → Nat → List Nat)) stepIdx =>
            buildDPStepLoop inputs n m w d rF.2 (d + stepIdx) st.2 st.1 pairs)
          (rInit.1, initTable) = buildDPStepLoop inputs n m w d rF.2 (d + s) st.2 st.1 pairs := by
        rw [List.range_succ, List.foldl_append]; rfl
      rw [hfold]
      have hstep := hstepLoop_spec (d + s) (by omega) (by omega) st.1 st.2 hext hgg hcnt pairs
        (allPairs_nodup e d) (fun p hp => allPairs_mem.mp hp)
      rcases hstep with ⟨heS, hlS, hgS, hcntS, hvalS⟩
      refine ⟨Extends_trans hext heS, by nlinarith, hgS,
        fun α hα h hh => hcntS (α, h) (allPairs_mem.mpr ⟨hα, hh⟩), ?_⟩
      intro table allow wiresIn α hα h hh
      have hidx : d + (s + 1) = (d + s) + 1 := by omega
      rw [hidx]
      exact hvalS table allow (hval table allow) (α, h) (allPairs_mem.mpr ⟨hα, hh⟩)

  rcases hDP_ind (n - d) (le_refl _) with ⟨heDP, hlDP, hgDP, hcntDP, hvalDP⟩
  set rDP := (List.range (n - d)).foldl
    (fun (st : List Gate × (Nat → Nat → List Nat)) stepIdx =>
      buildDPStepLoop inputs n m w d rF.2 (d + stepIdx) st.2 st.1 pairs)
    (rInit.1, initTable)
  have hdn_eq : d + (n - d) = n := by omega
  have hwrap_spec : ∀ (gs : List Gate) (L : List (Nat × Nat)),
      Extends rDP.1 gs → GoodGates inputs gs →
      (∀ p ∈ L, p.1 < 2 ^ e ∧ p.2 < 2 ^ d) →
      let res := buildWrapLoop inputs n m w d e rT.2 rDP.2 gs L
      Extends gs res.1 ∧
      res.1.length = gs.length + L.length * (e + (n + 1)) ∧
      GoodGates inputs res.1 ∧
      res.2.length = L.length ∧
      (∀ num ∈ res.2, num.length = n + 1 ∧ ∀ u ∈ num, u < inputs + res.1.length) ∧
      ∀ (table : Fin m → (Fin (w + 1) → Bool) → Bool) (allow : Fin n → Bool → Bool),
        let wiresIn := List.ofFn (fun a : Fin inputs =>
          if a.val < tableInputs then
            table ⟨(a.val / 2 ^ (w + 1)) % m, Nat.mod_lt _ hm⟩
              (fun b => (a.val % 2 ^ (w + 1)).testBit b.val)
          else
            let t' := a.val - tableInputs
            allow ⟨(t' / 2) % n, Nat.mod_lt _ hn⟩ (decide (t' % 2 = 1)))
        res.2.map (decodeNum wiresIn res.1) = L.map (fun p =>
          if (List.range e).all (fun k =>
            if hk : k < e then
              table ⟨n - d + k, by omega⟩ (fun b =>
                let q := (n - d + k + b.val) % n
                if n - d ≤ q then p.2.testBit (q - (n - d)) else p.1.testBit q)
            else true)
          then prefCount' table allow n p.1 p.2 else 0) := by
    intro gs L
    induction L generalizing gs with
    | nil =>
      intro _ hgg _
      refine ⟨Extends_refl gs, by simp [buildWrapLoop], hgg, by simp [buildWrapLoop],
        fun _ h => (by cases h), fun _ _ => rfl⟩
    | cons p rest ih =>
      intro hext hgg hmem
      rcases p with ⟨α, h⟩
      have hp_b := hmem (α, h) (List.mem_cons_self ..)
      dsimp only at hp_b
      have hrest_b : ∀ q ∈ rest, q.1 < 2 ^ e ∧ q.2 < 2 ^ d := fun q hq => hmem q (List.mem_cons_of_mem _ hq)
      simp only [buildWrapLoop]
      let ws := (List.range e).map (fun k => tableWire w (n - d + k) (dpWrapPat n w d α h (n - d + k)))
      have hwt_gs : rT.2 < inputs + gs.length := by
        have := Extends_len hInit.1; have := Extends_len heDP; have := Extends_len hext; omega
      have hws_lt : ∀ u ∈ ws, u < inputs + gs.length := by
        intro u hu
        simp only [ws, List.mem_map, List.mem_range] at hu
        rcases hu with ⟨k, hk, rfl⟩
        have := tableWire_lt (n := n) (m := m) (w := w) (i := n - d + k) (pat := dpWrapPat n w d α h (n - d + k)) (by omega) (packBits_lt (w + 1) _)
        rw [hinputs]; omega
      have hFl := emitAndList_spec (acc := rT.2) hgg hwt_gs hws_lt
      set rFl := emitAndList inputs gs rT.2 ws
      rcases hFl with ⟨heFl, hlFl, hgFl, hwFl, hvFl⟩
      have hcnt_p := hcntDP α hp_b.1 h hp_b.2
      have hcnt_lt : ∀ u ∈ rDP.2 α h, u < inputs + rFl.1.length := fun u hu => by
        have := hcnt_p.2 u hu; have := Extends_len hext; have := Extends_len heFl; omega
      have hMk := emitMask_spec (flag := rFl.2) hgFl hwFl hcnt_lt
      set rMk := emitMask inputs rFl.1 rFl.2 (rDP.2 α h)
      rcases hMk with ⟨heMk, hlMk, hgMk, hlenMk, hwsMk, hvMk⟩
      have hR := ih rMk.1 (Extends_trans hext (Extends_trans heFl heMk)) hgMk hrest_b
      set rR := buildWrapLoop inputs n m w d e rT.2 rDP.2 rMk.1 rest
      rcases hR with ⟨heR, hlR, hgR, hlenR, hwsR, hvR⟩
      refine ⟨Extends_trans heFl (Extends_trans heMk heR),
        by simp only [List.length_cons]; rw [hlR, hlMk, hlFl, hcnt_p.1]; simp [ws]; ring,
        hgR, by simp [hlenR], ?_, ?_⟩
      · intro num hnum
        rcases List.mem_cons.mp hnum with rfl | hnr
        · exact ⟨by omega, fun u hu => by have := hwsMk u hu; have := Extends_len heR; omega⟩
        · exact hwsR num hnr
      · intro table allow
        let wiresIn := List.ofFn (fun a : Fin inputs =>
          if a.val < tableInputs then
            table ⟨(a.val / 2 ^ (w + 1)) % m, Nat.mod_lt _ hm⟩
              (fun b => (a.val % 2 ^ (w + 1)).testBit b.val)
          else
            let t' := a.val - tableInputs
            allow ⟨(t' / 2) % n, Nat.mod_lt _ hn⟩ (decide (t' % 2 = 1)))
        have hlen_x : wiresIn.length = inputs := by simp [wiresIn]
        simp only [List.map_cons]
        congr 1
        · rw [decodeNum_extends heR (fun u hu => by rw [List.length_ofFn]; exact hwsMk u hu),
              hvMk wiresIn hlen_x, hvFl wiresIn hlen_x,
              wireVal_extends (Extends_trans hInit.1 (Extends_trans heDP hext)) (by rw [List.length_ofFn]; exact hwt_T),
              hT.2.2.2.2 wiresIn hlen_x, Bool.true_and,
              decodeNum_extends (Extends_trans hext heFl) (fun u hu => by rw [List.length_ofFn]; exact hcnt_p.2 u hu),
              hvalDP table allow α hp_b.1 h hp_b.2, hdn_eq]
          have hall_eq : ws.all (wireVal wiresIn gs) =
              (List.range e).all (fun k =>
                if hk : k < e then
                  table ⟨n - d + k, by omega⟩ (fun b =>
                    let q := (n - d + k + b.val) % n
                    if n - d ≤ q then h.testBit (q - (n - d)) else α.testBit q)
                else true) := by
            simp only [ws, List.all_map]
            rw [Bool.eq_iff_iff]
            simp only [List.all_eq_true, List.mem_range]
            constructor
            · intro hall k hk
              have hv := hall k hk
              dsimp only [Function.comp] at hv
              rw [wireVal_tableWire hn hm (by omega : n - d + k < m) (pat := dpWrapPat n w d α h (n - d + k)) (packBits_lt (w + 1) _) table allow] at hv
              simp only [hk, ↓reduceDIte]
              have hfeq : (fun b : Fin (w + 1) => (dpWrapPat n w d α h (n - d + k)).testBit b.val) =
                  (fun b : Fin (w + 1) =>
                    let q := (n - d + k + b.val) % n
                    if n - d ≤ q then h.testBit (q - (n - d)) else α.testBit q) := by
                funext b; unfold dpWrapPat; rw [packBits_testBit]; simp [b.isLt]
              rw [← hfeq]; exact hv
            · intro hall k hk
              have hv := hall k hk
              simp only [hk, ↓reduceDIte] at hv
              dsimp only [Function.comp]
              rw [wireVal_tableWire hn hm (by omega : n - d + k < m) (pat := dpWrapPat n w d α h (n - d + k)) (packBits_lt (w + 1) _) table allow]
              have hfeq : (fun b : Fin (w + 1) => (dpWrapPat n w d α h (n - d + k)).testBit b.val) =
                  (fun b : Fin (w + 1) =>
                    let q := (n - d + k + b.val) % n
                    if n - d ≤ q then h.testBit (q - (n - d)) else α.testBit q) := by
                funext b; unfold dpWrapPat; rw [packBits_testBit]; simp [b.isLt]
              rw [hfeq]; exact hv
          rw [hall_eq]
        · exact hvR table allow

  have hW := hwrap_spec rDP.1 pairs (Extends_refl _) hgDP (fun p hp => allPairs_mem.mp hp)
  set rWrap := buildWrapLoop inputs n m w d e rT.2 rDP.2 rDP.1 pairs
  rcases hW with ⟨heW, hlW, hgW, hlenW, hwsW, hvW⟩
  have hwf_W : rF.2 < inputs + rWrap.1.length := by
    have := Extends_len hFT; have := Extends_len hInit.1; have := Extends_len heDP; have := Extends_len heW
    omega
  have hSum := emitSumList_spec (wFalse := rF.2) hgW hwf_W hwsW
  rcases hSum with ⟨heS, hlS, hgS, hlenS, hwsS, hvS⟩
  dsimp only [buildDPos]
  refine ⟨hgS, ?_, hlenS, hwsS, ?_⟩
  ·
    have hlen_tot : (emitSumList inputs (n + 1) rWrap.1 rF.2 rWrap.2).1.length ≤
        2 + 2 ^ d * d + (n - d) * 2 ^ (d + e) * (2 + 11 * (n + 1)) +
        2 ^ (d + e) * (e + (n + 1)) + 9 * (n + 1) * 2 ^ (d + e) := by
      rw [hlS, hlW, hlenW, hpairs_len]
      rw [hpairs_len, hInitLen] at hlDP
      omega
    have h1 : 2 ^ d * d ≤ n * 2 ^ (d + e) := by
      calc 2 ^ d * d ≤ 2 ^ (d + e) * n := Nat.mul_le_mul h2d_le (by omega)
        _ = n * 2 ^ (d + e) := mul_comm _ _
    have h2 : (n - d) * 2 ^ (d + e) * (2 + 11 * (n + 1)) ≤ n * (2 + 11 * (n + 1)) * 2 ^ (d + e) := by
      have hnd : n - d ≤ n := by omega
      calc (n - d) * 2 ^ (d + e) * (2 + 11 * (n + 1))
          = (n - d) * (2 + 11 * (n + 1)) * 2 ^ (d + e) := by ring
        _ ≤ n * (2 + 11 * (n + 1)) * 2 ^ (d + e) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hnd)
    have h3 : 2 ^ (d + e) * (e + (n + 1)) ≤ (2 * n + 1) * 2 ^ (d + e) := by
      calc 2 ^ (d + e) * (e + (n + 1)) ≤ 2 ^ (d + e) * (2 * n + 1) := Nat.mul_le_mul_left _ (by omega)
        _ = (2 * n + 1) * 2 ^ (d + e) := mul_comm _ _
    have hcomb : n * 2 ^ (d + e) + n * (2 + 11 * (n + 1)) * 2 ^ (d + e) +
        (2 * n + 1) * 2 ^ (d + e) + 9 * (n + 1) * 2 ^ (d + e) ≤
        16 * (n + 1) ^ 2 * 2 ^ (d + e) := by
      calc n * 2 ^ (d + e) + n * (2 + 11 * (n + 1)) * 2 ^ (d + e) +
            (2 * n + 1) * 2 ^ (d + e) + 9 * (n + 1) * 2 ^ (d + e)
          = (n + n * (2 + 11 * (n + 1)) + (2 * n + 1) + 9 * (n + 1)) * 2 ^ (d + e) := by ring
        _ ≤ 16 * (n + 1) ^ 2 * 2 ^ (d + e) := Nat.mul_le_mul_right (2 ^ (d + e)) (dpos_size_coeff n)
    change (emitSumList inputs (n + 1) rWrap.1 rF.2 rWrap.2).1.length ≤ 16 * (n + 1) ^ 2 * 2 ^ (d + e) + 2
    omega
  ·
    intro table allow
    let wiresIn := List.ofFn (fun a : Fin inputs =>
      if a.val < tableInputs then
        table ⟨(a.val / 2 ^ (w + 1)) % m, Nat.mod_lt _ hm⟩
          (fun b => (a.val % 2 ^ (w + 1)).testBit b.val)
      else
        let t := a.val - tableInputs
        allow ⟨(t / 2) % n, Nat.mod_lt _ hn⟩ (decide (t % 2 = 1)))
    let sols := Finset.univ.filter (fun z : Fin (2 ^ n) =>
      (∀ j : Fin n, allow j (z.val.testBit j.val) = true) ∧
      ∀ i : Fin m, table i (fun p => z.val.testBit ((i.val + p.val) % n)) = true)
    have hlen_x : wiresIn.length = inputs := by simp [wiresIn]
    have hwf_v : wireVal wiresIn rWrap.1 rF.2 = false := by
      rw [wireVal_extends (Extends_trans hFT (Extends_trans hInit.1 (Extends_trans heDP heW)))
        (by omega), hF.2.2.2.2 wiresIn hlen_x]
    rw [hvS wiresIn hlen_x hwf_v, hvW table allow]

    have hsum_eq : (pairs.map (fun p =>
        if (List.range e).all (fun k =>
          if hk : k < e then
            table ⟨n - d + k, by omega⟩ (fun b =>
              let q := (n - d + k + b.val) % n
              if n - d ≤ q then p.2.testBit (q - (n - d)) else p.1.testBit q)
          else true)
        then prefCount' table allow n p.1 p.2 else 0)).sum = sols.card := by

      let keyOf : Fin (2 ^ n) → Nat × Nat := fun z => (z.val % 2 ^ e, z.val >>> (n - d))
      have hkey_mem : ∀ z : Fin (2 ^ n), keyOf z ∈ pairs.toFinset := by
        intro z
        rw [List.mem_toFinset, allPairs_mem]
        refine ⟨Nat.mod_lt _ (Nat.two_pow_pos e), ?_⟩
        rw [Nat.shiftRight_eq_div_pow]
        have hpow : 2 ^ n = 2 ^ (n - d) * 2 ^ d := by rw [← Nat.pow_add]; congr 1; omega
        have hz : z.val < 2 ^ (n - d) * 2 ^ d := by rw [← hpow]; exact z.isLt
        exact Nat.div_lt_of_lt_mul hz
      have hfib : ∀ p ∈ pairs,
          (sols.filter (fun z => keyOf z = p)).card =
          if (List.range e).all (fun k =>
            if hk : k < e then
              table ⟨n - d + k, by omega⟩ (fun b =>
                let q := (n - d + k + b.val) % n
                if n - d ≤ q then p.2.testBit (q - (n - d)) else p.1.testBit q)
            else true)
          then prefCount' table allow n p.1 p.2 else 0 := by
        intro p hp
        rcases p with ⟨α, h⟩
        have hpb := allPairs_mem.mp hp
        have hkey_iff : ∀ z : Fin (2 ^ n), keyOf z = (α, h) ↔
            (∀ j < e, z.val.testBit j = α.testBit j) ∧
            (∀ j < d, z.val.testBit (n - d + j) = h.testBit j) := by
          intro z
          constructor
          · intro hkeq
            have h1 : z.val % 2 ^ e = α := congrArg Prod.fst hkeq
            have h2 : z.val >>> (n - d) = h := congrArg Prod.snd hkeq
            refine ⟨fun j hj => ?_, fun j hj => ?_⟩
            · rw [← h1, Nat.testBit_mod_two_pow, decide_eq_true hj, Bool.true_and]
            · rw [← h2, Nat.testBit_shiftRight]
          · rintro ⟨h1, h2⟩
            apply Prod.ext
            · apply Nat.eq_of_testBit_eq; intro j
              rw [Nat.testBit_mod_two_pow]
              by_cases hj : j < e
              · simp only [decide_eq_true hj, Bool.true_and]; exact h1 j hj
              · simp only [decide_eq_false hj, Bool.false_and]
                exact (testBit_false_of_ge hpb.1 (by omega)).symm
            · apply Nat.eq_of_testBit_eq; intro j
              rw [Nat.testBit_shiftRight]
              by_cases hj : j < d
              · exact h2 j hj
              · rw [testBit_false_of_ge z.isLt (by omega), testBit_false_of_ge hpb.2 (by omega)]
        have hwrap_bit : ∀ z : Fin (2 ^ n), keyOf z = (α, h) →
            ∀ k < e, ∀ b : Fin (w + 1),
              z.val.testBit ((n - d + k + b.val) % n) =
                (let q := (n - d + k + b.val) % n
                 if n - d ≤ q then h.testBit (q - (n - d)) else α.testBit q) := by
          intro z hz k hk b
          have hbits := (hkey_iff z).mp hz
          set q := (n - d + k + b.val) % n
          have hq_lt : q < n := Nat.mod_lt _ hn
          by_cases hge : n - d ≤ q
          · simp only [hge, ↓reduceIte]
            have hidx : n - d + (q - (n - d)) = q := by omega
            have := hbits.2 (q - (n - d)) (by omega)
            rw [hidx] at this; exact this
          · simp only [hge, ↓reduceIte]

            have hbn : b.val % n ≤ d := by
              by_cases hwn : w ≤ n - 1
              · have : b.val < n := by omega
                rw [Nat.mod_eq_of_lt this]; omega
              · have := Nat.mod_lt b.val hn; omega
            have hq_eq : q = (n - d + k + b.val % n) % n := by
              dsimp only [q]
              symm
              rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
            have hq_lt_e : q < e := by
              have hsum_ge : n ≤ n - d + k + b.val % n := by
                by_contra hlt
                have : q = n - d + k + b.val % n := by rw [hq_eq, Nat.mod_eq_of_lt (by omega)]
                omega
              have hsum_lt : n - d + k + b.val % n < n + e := by omega
              have hsub : n - d + k + b.val % n = (n - d + k + b.val % n - n) + n := by omega
              rw [hq_eq, hsub, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
              omega
            exact hbits.1 q hq_lt_e
        split
        · rename_i hwrap_ok
          rw [List.all_eq_true] at hwrap_ok
          unfold prefCount' prefCount
          congr 1; ext z
          simp only [sols, Finset.mem_filter, Finset.mem_univ, true_and]
          rw [hkey_iff z]
          constructor
          · rintro ⟨⟨ha, ht⟩, ⟨h1, h2⟩⟩
            exact ⟨h1, h2, fun j _ => ha j, fun i _ => ht i⟩
          · rintro ⟨h1, h2, ha, ht⟩
            refine ⟨⟨fun j => ha j j.isLt, fun i => ?_⟩, h1, h2⟩
            by_cases hi : i.val + d < n
            · exact ht i hi
            · have hk_lt : i.val - (n - d) < e := by omega
              have hok := hwrap_ok (i.val - (n - d)) (List.mem_range.mpr hk_lt)
              simp only [hk_lt, ↓reduceDIte] at hok
              have hi_eq : n - d + (i.val - (n - d)) = i.val := by omega
              have hfin : (⟨n - d + (i.val - (n - d)), by omega⟩ : Fin m) = i := Fin.ext hi_eq
              rw [hfin] at hok
              have hfeq : (fun b : Fin (w + 1) => z.val.testBit ((i.val + b.val) % n)) =
                  (fun b : Fin (w + 1) =>
                    let q := (n - d + (i.val - (n - d)) + b.val) % n
                    if n - d ≤ q then h.testBit (q - (n - d)) else α.testBit q) := by
                funext b
                conv_lhs => rw [← hi_eq]
                exact hwrap_bit z ((hkey_iff z).mpr ⟨h1, h2⟩) (i.val - (n - d)) hk_lt b
              rw [hfeq]; exact hok
        · rename_i hwrap_bad
          rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
          intro z hz
          simp only [sols, Finset.mem_filter, Finset.mem_univ, true_and] at hz
          rcases hz with ⟨⟨_, ht⟩, hkz⟩
          apply hwrap_bad
          rw [List.all_eq_true]
          intro k hk
          rw [List.mem_range] at hk
          simp only [hk, ↓reduceDIte]
          have hti := ht ⟨n - d + k, by omega⟩
          have hfeq : (fun b : Fin (w + 1) =>
              let q := (n - d + k + b.val) % n
              if n - d ≤ q then h.testBit (q - (n - d)) else α.testBit q) =
              (fun b : Fin (w + 1) => z.val.testBit ((n - d + k + b.val) % n)) := by
            funext b; exact (hwrap_bit z hkz k hk b).symm
          rw [hfeq]; exact hti
      have hlist_finset : (pairs.map (fun p =>
          if (List.range e).all (fun k =>
            if hk : k < e then
              table ⟨n - d + k, by omega⟩ (fun b =>
                let q := (n - d + k + b.val) % n
                if n - d ≤ q then p.2.testBit (q - (n - d)) else p.1.testBit q)
            else true)
          then prefCount' table allow n p.1 p.2 else 0)).sum =
          ∑ p ∈ pairs.toFinset, (sols.filter (fun z => keyOf z = p)).card := by
        rw [← List.sum_toFinset _ (allPairs_nodup e d)]
        apply Finset.sum_congr rfl
        intro p hp
        exact (hfib p (List.mem_toFinset.mp hp)).symm
      rw [hlist_finset]
      have hpart_sols : sols.card = ∑ p ∈ pairs.toFinset, (sols.filter (fun z => keyOf z = p)).card := by
        rw [← Finset.card_biUnion]
        · congr 1; ext z; simp only [Finset.mem_biUnion, Finset.mem_filter]
          exact ⟨fun hz => ⟨keyOf z, hkey_mem z, hz, rfl⟩, fun ⟨_, _, hz, _⟩ => hz⟩
        · intro p1 _ p2 _ hne
          dsimp only [Function.onFun]
          rw [Finset.disjoint_left]; intro z hz1 hz2
          simp only [Finset.mem_filter] at hz1 hz2
          exact hne (hz1.2.symm.trans hz2.2)
      exact hpart_sols.symm
    rw [hsum_eq]
    apply Nat.mod_eq_of_lt
    have hcard_le : sols.card ≤ 2 ^ n := by
      exact le_trans (Finset.card_filter_le _ _) (by simp)
    have hlt2 : 2 ^ n < 2 ^ (n + 1) := Nat.pow_lt_pow_right (by omega) (by omega)
    omega

private theorem main_thm (n m w : Nat) (hn : 0 < n) (hm : 0 < m) (hmn : m ≤ n) :
    let tableInputs := m * 2 ^ (w + 1)
    let inputs := tableInputs + 2 * n
    let d := min w (n - 1)
    ∃ (C : PEqualNP.CircuitLowerBounds.Circuit) (outBit : Fin (n + 1) → Nat),
      PEqualNP.MetaComplexity.FanInTwo C ∧
      PEqualNP.MetaComplexity.NestedCover.ReadsBack inputs C ∧
      C.size ≤ 16 * (n + 1) ^ 2 * 2 ^ (d + (m + d - n)) + 2 ∧
      C.output = outBit 0 ∧ (∀ j, outBit j < inputs + C.size) ∧
      ∀ (table : Fin m → (Fin (w + 1) → Bool) → Bool) (allow : Fin n → Bool → Bool),
        let wiresIn := List.ofFn (fun a : Fin inputs =>
          if a.val < tableInputs then
            table ⟨(a.val / 2 ^ (w + 1)) % m, Nat.mod_lt _ hm⟩
              (fun b => (a.val % 2 ^ (w + 1)).testBit b.val)
          else
            let t := a.val - tableInputs
            allow ⟨(t / 2) % n, Nat.mod_lt _ hn⟩ (decide (t % 2 = 1)))
        let sols := Finset.univ.filter (fun z : Fin (2 ^ n) =>
          (∀ j : Fin n, allow j (z.val.testBit j.val) = true) ∧
          ∀ i : Fin m, table i (fun p => z.val.testBit ((i.val + p.val) % n)) = true)
        ∀ b : Fin (n + 1), (C.wires wiresIn).getD (outBit b) false = sols.card.testBit b.val := by
  intro tableInputs inputs d
  have hbuild : ∃ (gs : List Gate) (cnt : List Nat),
      GoodGates inputs gs ∧
      gs.length ≤ 16 * (n + 1) ^ 2 * 2 ^ (d + (m + d - n)) + 2 ∧
      cnt.length = n + 1 ∧ (∀ u ∈ cnt, u < inputs + gs.length) ∧
      ∀ (table : Fin m → (Fin (w + 1) → Bool) → Bool) (allow : Fin n → Bool → Bool),
        let wiresIn := List.ofFn (fun a : Fin inputs =>
          if a.val < tableInputs then
            table ⟨(a.val / 2 ^ (w + 1)) % m, Nat.mod_lt _ hm⟩
              (fun b => (a.val % 2 ^ (w + 1)).testBit b.val)
          else
            let t := a.val - tableInputs
            allow ⟨(t / 2) % n, Nat.mod_lt _ hn⟩ (decide (t % 2 = 1)))
        let sols := Finset.univ.filter (fun z : Fin (2 ^ n) =>
          (∀ j : Fin n, allow j (z.val.testBit j.val) = true) ∧
          ∀ i : Fin m, table i (fun p => z.val.testBit ((i.val + p.val) % n)) = true)
        decodeNum wiresIn gs cnt = sols.card := by
    by_cases hd0 : d = 0
    · refine ⟨(buildD0 n m w).1, (buildD0 n m w).2, ?_⟩
      simpa [hd0] using buildD0_spec hn hm hmn hd0
    · refine ⟨(buildDPos n m w).1, (buildDPos n m w).2, ?_⟩
      exact buildDPos_spec hn hm hmn (by omega)
  rcases hbuild with ⟨gs, cnt, hgg, hlen_g, hlen_c, hws_c, hval⟩
  let outBit : Fin (n + 1) → Nat := fun b => cnt.getD b.val 0
  let C : Circuit := ⟨gs, outBit 0⟩
  refine ⟨C, outBit, hgg.1, hgg.2, hlen_g, rfl, ?_, ?_⟩
  · intro j
    have hmem : cnt.getD j.val 0 ∈ cnt := by
      have hlt : j.val < cnt.length := by omega
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
      exact List.getElem_mem hlt
    exact hws_c _ hmem
  · intro table allow wiresIn sols b
    have hd := decodeNum_testBit wiresIn gs cnt b.val
    rw [hval table allow] at hd
    have hlt : b.val < cnt.length := by omega
    simp only [hlt, ↓reduceIte] at hd
    exact hd.symm

end aux.C045

theorem aux.C045 : ∀ (n m w : Nat) (hn : 0 < n) (hm : 0 < m), m ≤ n →
  let tableInputs := m * 2 ^ (w + 1)
  let inputs := tableInputs + 2 * n
  let d := min w (n - 1)
  ∃ (C : PEqualNP.CircuitLowerBounds.Circuit) (outBit : Fin (n + 1) → Nat),
    PEqualNP.MetaComplexity.FanInTwo C ∧
    PEqualNP.MetaComplexity.NestedCover.ReadsBack inputs C ∧
    C.size ≤ 16 * (n + 1) ^ 2 * 2 ^ (d + (m + d - n)) + 2 ∧
    C.output = outBit 0 ∧ (∀ j, outBit j < inputs + C.size) ∧
    ∀ (table : Fin m → (Fin (w + 1) → Bool) → Bool) (allow : Fin n → Bool → Bool),
      let wiresIn := List.ofFn (fun a : Fin inputs =>
        if a.val < tableInputs then
          table ⟨(a.val / 2 ^ (w + 1)) % m, Nat.mod_lt _ hm⟩
            (fun b => (a.val % 2 ^ (w + 1)).testBit b.val)
        else
          let t := a.val - tableInputs
          allow ⟨(t / 2) % n, Nat.mod_lt _ hn⟩ (decide (t % 2 = 1)))
      let sols := Finset.univ.filter (fun z : Fin (2 ^ n) =>
        (∀ j : Fin n, allow j (z.val.testBit j.val) = true) ∧
        ∀ i : Fin m, table i (fun p => z.val.testBit ((i.val + p.val) % n)) = true)
      ∀ b : Fin (n + 1), (C.wires wiresIn).getD (outBit b) false = sols.card.testBit b.val :=
  PEqualNP.Outside.L_clb_118.aux.C045.main_thm

namespace aux.C062

open PEqualNP.CircuitLowerBounds
open PEqualNP.MetaComplexity
open PEqualNP.MetaComplexity.NestedCover
open PEqualNP.NotBracket

def evalWires (gs : List Gate) (x : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) x

lemma evalWires_append (gs₁ gs₂ : List Gate) (x : List Bool) :
    evalWires (gs₁ ++ gs₂) x = evalWires gs₂ (evalWires gs₁ x) := by
  unfold evalWires
  rw [List.foldl_append]

lemma evalWires_length (gs : List Gate) (x : List Bool) :
    (evalWires gs x).length = x.length + gs.length := by
  induction gs generalizing x with
  | nil => simp [evalWires]
  | cons g tl ih =>
    simp only [evalWires, List.foldl_cons]
    have := ih (x ++ [g.op.eval (g.inputs.map fun i => x.getD i false)])
    unfold evalWires at this
    rw [this, List.length_append, List.length_singleton, List.length_cons]
    omega

lemma getD_append_left {α : Type*} (l₁ l₂ : List α) (d : α) {i : ℕ} (hi : i < l₁.length) :
    (l₁ ++ l₂).getD i d = l₁.getD i d := by
  rw [List.getD_eq_getElem _ _ (by rw [List.length_append]; omega),
    List.getD_eq_getElem _ _ hi, List.getElem_append_left hi]

lemma getD_append_singleton_last {α : Type*} (l : List α) (a d : α) :
    (l ++ [a]).getD l.length d = a := by
  rw [List.getD_eq_getElem _ _ (by simp), List.getElem_append_right (le_refl _)]
  simp

lemma evalWires_snoc_last (gs : List Gate) (g : Gate) (x : List Bool) :
    (evalWires (gs ++ [g]) x).getD (x.length + gs.length) false =
      g.op.eval (g.inputs.map fun i => (evalWires gs x).getD i false) := by
  rw [evalWires_append]
  unfold evalWires
  simp only [List.foldl_cons, List.foldl_nil]
  rw [← evalWires_length gs x]
  exact getD_append_singleton_last (evalWires gs x) _ false

lemma getD_of_le {α : Type*} (l : List α) (d : α) {i : ℕ} (hi : l.length ≤ i) :
    l.getD i d = d := by
  simp [List.getD, List.getElem?_eq_none hi]

lemma evalWires_snoc_old (gs : List Gate) (g : Gate) (x : List Bool) {i : ℕ}
    (hi : i < x.length + gs.length) :
    (evalWires (gs ++ [g]) x).getD i false = (evalWires gs x).getD i false := by
  rw [evalWires_append]
  change (evalWires gs x ++ [g.op.eval (g.inputs.map fun k => (evalWires gs x).getD k false)]).getD i false = _
  apply getD_append_left
  rw [evalWires_length]
  exact hi

lemma gateOp_eval_mono {op : GateOp} (hop : op = GateOp.and ∨ op = GateOp.or)
    {l₁ l₂ : List Bool} (hlen : l₁.length = l₂.length)
    (hle : ∀ i (hi : i < l₁.length), l₁[i] = true → l₂[i]'(hlen ▸ hi) = true) :
    op.eval l₁ = true → op.eval l₂ = true := by
  rcases hop with rfl | rfl
  · simp only [GateOp.eval, List.all_eq_true, id_eq]
    intro h1 b hb
    rcases List.mem_iff_getElem.mp hb with ⟨i, hi, rfl⟩
    have hi1 : i < l₁.length := hlen ▸ hi
    exact hle i hi1 (h1 l₁[i] (List.getElem_mem hi1))
  · simp only [GateOp.eval, List.any_eq_true, id_eq]
    rintro ⟨b, hb, rfl⟩
    rcases List.mem_iff_getElem.mp hb with ⟨i, hi, heq⟩
    exact ⟨l₂[i]'(hlen ▸ hi), List.getElem_mem _, hle i hi heq⟩

lemma exists_rise_between {L : ℕ} (v : Fin (L + 1) → Bool)
    {a b : ℕ} (hab : a ≤ b) (hb : b ≤ L)
    (ha0 : v ⟨a, by omega⟩ = false) (hb1 : v ⟨b, by omega⟩ = true) :
    ∃ s : Fin L, a ≤ s.val ∧ s.val < b ∧ v s.castSucc = false ∧ v s.succ = true := by
  induction b with
  | zero =>
    have ha' : a = 0 := by omega
    subst ha'
    rw [ha0] at hb1
    exact Bool.noConfusion hb1
  | succ b' ih =>
    by_cases heq : a = b' + 1
    · subst heq
      rw [ha0] at hb1
      exact Bool.noConfusion hb1
    · have hab' : a ≤ b' := by omega
      cases hvb' : v ⟨b', by omega⟩
      · refine ⟨⟨b', by omega⟩, hab', by dsimp; omega, hvb', hb1⟩
      · rcases ih hab' (by omega) ha0 hvb' with ⟨s, hs1, hs2, hs3, hs4⟩
        exact ⟨s, hs1, by omega, hs3, hs4⟩

lemma card_le_of_between {L : ℕ} (A D : Finset (Fin L))
    (hbet : ∀ a₁ ∈ A, ∀ a₂ ∈ A, a₁.val < a₂.val → ∃ d ∈ D, a₁.val < d.val ∧ d.val < a₂.val) :
    A.card ≤ D.card + 1 := by
  by_cases hA : A.Nonempty
  · set m := A.max' hA
    have hm : m ∈ A := Finset.max'_mem A hA
    set A' := A.erase m
    have hcardA : A'.card + 1 = A.card := Finset.card_erase_add_one hm
    have hex : ∀ a ∈ A', ∃ d ∈ D, a.val < d.val ∧ d.val < m.val := by
      intro a ha
      have hne : a ≠ m := (Finset.mem_erase.mp ha).1
      have haA : a ∈ A := Finset.mem_of_mem_erase ha
      have hle : a ≤ m := Finset.le_max' A a haA
      have hlt : a.val < m.val := lt_of_le_of_ne hle (fun h => hne (Fin.ext h))
      exact hbet a haA m hm hlt
    let f : Fin L → Fin L := fun a =>
      if h : (D.filter (fun d => a.val < d.val)).Nonempty then
        (D.filter (fun d => a.val < d.val)).min' h
      else a
    have hf_mem : ∀ a ∈ A', f a ∈ D := by
      intro a ha
      rcases hex a ha with ⟨d, hd, hlt, _⟩
      have hne : (D.filter (fun d => a.val < d.val)).Nonempty :=
        ⟨d, Finset.mem_filter.mpr ⟨hd, hlt⟩⟩
      simp only [f, hne, ↓reduceDIte]
      exact (Finset.mem_filter.mp (Finset.min'_mem _ hne)).1
    have hf_lt : ∀ a₁ ∈ A', ∀ a₂ ∈ A', a₁.val < a₂.val → (f a₁).val < (f a₂).val := by
      intro a₁ ha₁ a₂ ha₂ hlt
      rcases hbet a₁ (Finset.mem_of_mem_erase ha₁) a₂ (Finset.mem_of_mem_erase ha₂) hlt with
        ⟨d, hd, hd1, hd2⟩
      have hne1 : (D.filter (fun x => a₁.val < x.val)).Nonempty :=
        ⟨d, Finset.mem_filter.mpr ⟨hd, hd1⟩⟩
      rcases hex a₂ ha₂ with ⟨d₂, hd₂, hd₂1, _⟩
      have hne2 : (D.filter (fun x => a₂.val < x.val)).Nonempty :=
        ⟨d₂, Finset.mem_filter.mpr ⟨hd₂, hd₂1⟩⟩
      have h1 : (f a₁).val ≤ d.val := by
        simp only [f, hne1, ↓reduceDIte]
        exact Finset.min'_le _ d (Finset.mem_filter.mpr ⟨hd, hd1⟩)
      have h2 : a₂.val < (f a₂).val := by
        simp only [f, hne2, ↓reduceDIte]
        exact (Finset.mem_filter.mp (Finset.min'_mem _ hne2)).2
      omega
    have hf_inj : Set.InjOn f (A' : Set (Fin L)) := by
      intro a₁ ha₁ a₂ ha₂ hfeq
      by_contra hne
      have ha₁' : a₁ ∈ A' := Finset.mem_coe.mp ha₁
      have ha₂' : a₂ ∈ A' := Finset.mem_coe.mp ha₂
      have hne_val : a₁.val ≠ a₂.val := fun h => hne (Fin.ext h)
      rcases lt_or_gt_of_ne hne_val with hlt | hlt
      · have := hf_lt a₁ ha₁' a₂ ha₂' hlt; rw [hfeq] at this; omega
      · have := hf_lt a₂ ha₂' a₁ ha₁' hlt; rw [hfeq] at this; omega
    have hle : A'.card ≤ D.card := by
      calc A'.card = (A'.image f).card := (Finset.card_image_of_injOn hf_inj).symm
        _ ≤ D.card := Finset.card_le_card (Finset.image_subset_iff.mpr hf_mem)
    omega
  · rw [Finset.not_nonempty_iff_eq_empty.mp hA]
    simp

def drops {I L : ℕ} (xs : Fin (L + 1) → List Bool) (gs : List Gate) : Finset (Fin L) :=
  Finset.univ.filter (fun t : Fin L =>
    ∃ w < I + gs.length,
      (evalWires gs (xs t.castSucc)).getD w false = true ∧
      (evalWires gs (xs t.succ)).getD w false = false)

lemma markov_drops_bound {I L : ℕ} (xs : Fin (L + 1) → List Bool)
    (hlen : ∀ t : Fin (L + 1), (xs t).length = I)
    (hmono : ∀ t : Fin L, ∀ w < I,
      (xs t.castSucc).getD w false = true → (xs t.succ).getD w false = true) :
    ∀ gs : List Gate,
      (∀ g ∈ gs, (g.op = .and ∨ g.op = .or ∨ g.op = .not) ∧ g.inputs.length ≤ 2) →
      (drops (I := I) xs gs).card + 1 ≤ 2 ^ notCount ⟨gs, 0⟩ := by
  intro gs
  induction gs using List.reverseRecOn with
  | nil =>
    intro _
    have hemp : drops (I := I) xs [] = ∅ := by
      ext t
      simp only [drops, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false, not_exists, List.length_nil, Nat.add_zero]
      rintro w ⟨hw, h1, h2⟩
      exact Bool.noConfusion ((hmono t w hw h1).symm.trans h2)
    rw [hemp]
    simp [notCount]
  | append_singleton gs g ih =>
    intro hfan
    have hfan_pre : ∀ g' ∈ gs, (g'.op = .and ∨ g'.op = .or ∨ g'.op = .not) ∧ g'.inputs.length ≤ 2 :=
      fun g' hg' => hfan g' (List.mem_append_left _ hg')
    have hg_fan := hfan g (List.mem_append_right _ (List.mem_singleton_self g))
    have hih := ih hfan_pre
    set D := drops (I := I) xs gs
    set v : Fin (L + 1) → Bool := fun t => (evalWires (gs ++ [g]) (xs t)).getD (I + gs.length) false
    set newD : Finset (Fin L) := Finset.univ.filter (fun t : Fin L => v t.castSucc = true ∧ v t.succ = false)
    have hsplit : drops (I := I) xs (gs ++ [g]) = D ∪ newD := by
      ext t
      simp only [drops, D, newD, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        List.length_append, List.length_singleton]
      constructor
      · rintro ⟨w, hw, h1, h2⟩
        by_cases hlt : w < I + gs.length
        · left
          refine ⟨w, hlt, ?_, ?_⟩
          · rwa [evalWires_snoc_old gs g (xs t.castSucc) (by rw [hlen]; exact hlt)] at h1
          · rwa [evalWires_snoc_old gs g (xs t.succ) (by rw [hlen]; exact hlt)] at h2
        · have heq : w = I + gs.length := by omega
          subst heq
          exact Or.inr ⟨h1, h2⟩
      · rintro (⟨w, hw, h1, h2⟩ | ⟨h1, h2⟩)
        · refine ⟨w, by omega, ?_, ?_⟩
          · rw [evalWires_snoc_old gs g (xs t.castSucc) (by rw [hlen]; exact hw)]; exact h1
          · rw [evalWires_snoc_old gs g (xs t.succ) (by rw [hlen]; exact hw)]; exact h2
        · exact ⟨I + gs.length, by omega, h1, h2⟩
    have hv_eq : ∀ t : Fin (L + 1),
        v t = g.op.eval (g.inputs.map fun i => (evalWires gs (xs t)).getD i false) := by
      intro t
      dsimp only [v]
      rw [← hlen t]
      exact evalWires_snoc_last gs g (xs t)
    rcases hg_fan.1 with hop | hop | hop
    · have hnc : notCount ⟨gs ++ [g], 0⟩ = notCount ⟨gs, 0⟩ := by
        unfold notCount
        simp [List.filter_append, hop]
      have hsub : newD ⊆ D := by
        intro t ht
        simp only [newD, Finset.mem_filter, Finset.mem_univ, true_and] at ht
        by_contra hnd
        have hnondec : ∀ i : ℕ, (evalWires gs (xs t.castSucc)).getD i false = true →
            (evalWires gs (xs t.succ)).getD i false = true := by
          intro i hi
          by_cases hilt : i < I + gs.length
          · cases h2 : (evalWires gs (xs t.succ)).getD i false
            · exfalso
              apply hnd
              simp only [D, drops, Finset.mem_filter, Finset.mem_univ, true_and]
              exact ⟨i, hilt, hi, h2⟩
            · rfl
          · rw [getD_of_le _ _ (by rw [evalWires_length, hlen]; omega)] at hi
            exact Bool.noConfusion hi
        have htrue : v t.succ = true := by
          have h1 := ht.1
          rw [hv_eq] at h1 ⊢
          refine gateOp_eval_mono (Or.inl hop) (by simp) (fun idx hidx hval => ?_) h1
          simp only [List.length_map] at hidx
          simp only [List.getElem_map] at hval ⊢
          exact hnondec g.inputs[idx] hval
        rw [ht.2] at htrue
        exact Bool.noConfusion htrue
      rw [hsplit, Finset.union_eq_left.mpr hsub, hnc]
      exact hih
    · have hnc : notCount ⟨gs ++ [g], 0⟩ = notCount ⟨gs, 0⟩ := by
        unfold notCount
        simp [List.filter_append, hop]
      have hsub : newD ⊆ D := by
        intro t ht
        simp only [newD, Finset.mem_filter, Finset.mem_univ, true_and] at ht
        by_contra hnd
        have hnondec : ∀ i : ℕ, (evalWires gs (xs t.castSucc)).getD i false = true →
            (evalWires gs (xs t.succ)).getD i false = true := by
          intro i hi
          by_cases hilt : i < I + gs.length
          · cases h2 : (evalWires gs (xs t.succ)).getD i false
            · exfalso
              apply hnd
              simp only [D, drops, Finset.mem_filter, Finset.mem_univ, true_and]
              exact ⟨i, hilt, hi, h2⟩
            · rfl
          · rw [getD_of_le _ _ (by rw [evalWires_length, hlen]; omega)] at hi
            exact Bool.noConfusion hi
        have htrue : v t.succ = true := by
          have h1 := ht.1
          rw [hv_eq] at h1 ⊢
          refine gateOp_eval_mono (Or.inr hop) (by simp) (fun idx hidx hval => ?_) h1
          simp only [List.length_map] at hidx
          simp only [List.getElem_map] at hval ⊢
          exact hnondec g.inputs[idx] hval
        rw [ht.2] at htrue
        exact Bool.noConfusion htrue
      rw [hsplit, Finset.union_eq_left.mpr hsub, hnc]
      exact hih
    · have hnc : notCount ⟨gs ++ [g], 0⟩ = notCount ⟨gs, 0⟩ + 1 := by
        unfold notCount
        simp [List.filter_append, hop]
      set A := newD \ D
      have hbet : ∀ a₁ ∈ A, ∀ a₂ ∈ A, a₁.val < a₂.val → ∃ d ∈ D, a₁.val < d.val ∧ d.val < a₂.val := by
        intro a₁ ha₁ a₂ ha₂ hlt
        have ha₁' := Finset.mem_filter.mp (Finset.mem_sdiff.mp ha₁).1
        have ha₂' := Finset.mem_filter.mp (Finset.mem_sdiff.mp ha₂).1
        rcases exists_rise_between v (a := a₁.val + 1) (b := a₂.val) (by omega) (by omega)
            ha₁'.2.2 ha₂'.2.1 with ⟨s, hs1, hs2, hsf, hst⟩
        refine ⟨s, ?_, by omega, hs2⟩
        rw [hv_eq, hop] at hsf hst
        cases hin : g.inputs with
        | nil =>
          simp [hin, GateOp.eval] at hsf
        | cons w0 _ =>
          simp only [hin, List.map_cons, GateOp.eval, List.headD_cons, Bool.not_eq_false',
            Bool.not_eq_true'] at hsf hst
          have hw0_lt : w0 < I + gs.length := by
            by_contra hge
            rw [getD_of_le _ _ (by rw [evalWires_length, hlen]; omega)] at hsf
            exact Bool.noConfusion hsf
          simp only [D, drops, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨w0, hw0_lt, hsf, hst⟩
      have hA_le : A.card ≤ D.card + 1 := card_le_of_between A D hbet
      have hunion : D ∪ newD = D ∪ A := by
        ext x; simp only [A, Finset.mem_union, Finset.mem_sdiff]; tauto
      have hcard_u : (D ∪ newD).card ≤ D.card + A.card := by
        rw [hunion]; exact Finset.card_union_le D A
      rw [hsplit, hnc, Nat.pow_succ]
      omega

end aux.C062

namespace aux.C068

namespace GateBridgeN

open PEqualNP.CircuitLowerBounds
open PEqualNP.MetaComplexity (FanInTwo)
open PEqualNP.MetaComplexity.NestedCover (ReadsBack)
open PEqualNP.NotBracket (notCount)

variable {α : Type*}

private def Scheduled (n : Nat) (F : α → (Fin n → Bool) → Bool) (k nc : Nat) (S : Set α) : Prop :=
  ∃ gs : List Gate, gs.length = k ∧ notCount ⟨gs, 0⟩ = nc ∧ ReadsBack n ⟨gs, 0⟩ ∧ FanInTwo ⟨gs, 0⟩ ∧
    ∀ a ∈ S, ∃ i : Nat, i < n + k ∧
      ∀ x : Fin n → Bool, ((Circuit.mk gs 0).wires (List.ofFn x)).getD i false = F a x

private theorem wireLength (C : Circuit) (w : List Bool) :
    (C.wires w).length = w.length + C.gates.length := by
  rcases C with ⟨gs, out⟩
  change (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
    w).length = w.length + gs.length
  induction gs generalizing w with
  | nil => simp
  | cons g gs ih =>
    rw [List.foldl_cons, ih]
    simp only [List.length_append, List.length_cons, List.length_nil]
    omega

private theorem start {n : Nat} {F : α → (Fin n → Bool) → Bool}
    (input : Fin n → α) (h : ∀ i x, F (input i) x = x i) :
    Scheduled n F 0 0 (Set.range input) := by
  refine ⟨[], rfl, rfl, ?_, ?_, ?_⟩
  · simp [ReadsBack]
  · simp [FanInTwo]
  · intro a ha
    obtain ⟨i, rfl⟩ := Set.mem_range.mp ha
    refine ⟨i.val, by simp, fun x => ?_⟩
    change (List.ofFn x).getD i.val false = F (input i) x
    rw [List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn, h i x]

private theorem restrict {n k nc : Nat} {F : α → (Fin n → Bool) → Bool} {S T : Set α}
    (h : Scheduled n F k nc S) (hsub : T ⊆ S) : Scheduled n F k nc T := by
  obtain ⟨gs, hs, hnc, hr, hf, hw⟩ := h
  exact ⟨gs, hs, hnc, hr, hf, fun a ha => hw a (hsub ha)⟩

private theorem realizeDeps {n k : Nat} {F : α → (Fin n → Bool) → Bool} {S : Set α}
    {gs : List Gate}
    (hw : ∀ a ∈ S, ∃ i : Nat, i < n + k ∧
      ∀ x : Fin n → Bool, ((Circuit.mk gs 0).wires (List.ofFn x)).getD i false = F a x)
    (deps : List α) (hdeps : ∀ a ∈ deps, a ∈ S) :
    ∃ is : List Nat, is.length = deps.length ∧ (∀ i ∈ is, i < n + k) ∧
      ∀ x : Fin n → Bool,
        is.map (fun i => ((Circuit.mk gs 0).wires (List.ofFn x)).getD i false) =
          deps.map (fun a => F a x) := by
  induction deps with
  | nil => exact ⟨[], rfl, by simp, by simp⟩
  | cons a deps ih =>
    obtain ⟨i, hi, hval⟩ := hw a (hdeps a List.mem_cons_self)
    obtain ⟨is, hlen, hbound, hvals⟩ := ih (fun b hb => hdeps b (List.mem_cons_of_mem a hb))
    refine ⟨i :: is, by simp [hlen], ?_, fun x => ?_⟩
    · intro j hj
      rcases List.mem_cons.mp hj with rfl | hj
      · exact hi
      · exact hbound j hj
    · simp only [List.map_cons, hval x, hvals x]

private def isNotGate : GateOp → Nat
  | .not => 1
  | _ => 0

private theorem push {n k nc : Nat} {F : α → (Fin n → Bool) → Bool} {S : Set α}
    (h : Scheduled n F k nc S) (op : GateOp) (deps : List α) (out : α)
    (hop : op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp))
    (hlen : deps.length ≤ 2) (hdeps : ∀ a ∈ deps, a ∈ S)
    (hval : ∀ x, F out x = op.eval (deps.map fun a => F a x)) :
    Scheduled n F (k + 1) (nc + isNotGate op) (insert out S) := by
  obtain ⟨gs, hgs, hnc, hr, hf, hw⟩ := h
  obtain ⟨is, his, hbound, hvalues⟩ := realizeDeps hw deps hdeps
  let g : Gate := ⟨op, is⟩
  have hlength (x : Fin n → Bool) :
      ((Circuit.mk gs 0).wires (List.ofFn x)).length = n + k := by
    rw [wireLength]
    simpa using congrArg (n + ·) hgs
  have hsnoc (x : Fin n → Bool) :
      (Circuit.mk (gs ++ [g]) 0).wires (List.ofFn x) =
        (Circuit.mk gs 0).wires (List.ofFn x) ++ [F out x] := by
    simp only [Circuit.wires, List.foldl_append, List.foldl_cons, List.foldl_nil]
    change (Circuit.mk gs 0).wires (List.ofFn x) ++
      [op.eval (is.map fun i => ((Circuit.mk gs 0).wires (List.ofFn x)).getD i false)] =
        (Circuit.mk gs 0).wires (List.ofFn x) ++ [F out x]
    rw [hvalues x, hval x]
  have hnc_new : notCount ⟨gs ++ [g], 0⟩ = nc + isNotGate op := by
    dsimp only [notCount] at hnc ⊢
    rw [List.filter_append, List.length_append, hnc, List.filter_cons, List.filter_nil]
    cases op <;> rfl
  refine ⟨gs ++ [g], by simp [hgs], hnc_new, ?_, ?_, ?_⟩
  · intro j hj i hi
    change j < (gs ++ [g]).length at hj
    change i ∈ ((gs ++ [g]).getD j ⟨GateOp.or, []⟩).inputs at hi
    by_cases hj' : j < gs.length
    · rw [List.getD_append _ _ _ _ hj'] at hi
      exact hr j hj' i hi
    · have heq : j = gs.length := by
        simp only [List.length_append, List.length_singleton] at hj
        omega
      subst j
      rw [List.getD_append_right _ _ _ _ le_rfl] at hi
      have hi' : i ∈ is := by simpa [g] using hi
      simpa [hgs] using hbound i hi'
  · intro g' hg'
    change g' ∈ gs ++ [g] at hg'
    rcases List.mem_append.mp hg' with hg' | hg'
    · exact hf g' hg'
    · have heq : g' = g := List.mem_singleton.mp hg'
      subst g'
      refine ⟨hop, ?_⟩
      change is.length ≤ 2
      simpa only [his] using hlen
  · intro a ha
    rcases Set.mem_insert_iff.mp ha with rfl | ha
    · refine ⟨n + k, by omega, fun x => ?_⟩
      rw [hsnoc x, List.getD_append_right _ _ _ _ (by simp [hlength x])]
      simp [hlength x]
    · obtain ⟨i, hi, hval'⟩ := hw a ha
      refine ⟨i, by omega, fun x => ?_⟩
      rw [hsnoc x, List.getD_append _ _ _ _ (by simpa [hlength x] using hi), hval' x]

end GateBridgeN

namespace Build068

open PEqualNP.CircuitLowerBounds

variable {n : Nat}
private abbrev Sig (n : Nat) := (Fin n → Bool) → Bool

private def BuildN (A B : Set (Sig n)) (b nb : Nat) : Prop :=
  True ∧ (∀ {m mn S}, GateBridgeN.Scheduled n id m mn S → A ⊆ S →
    ∃ c ≤ b, ∃ cn ≤ nb, GateBridgeN.Scheduled n id (m + c) (mn + cn) (S ∪ B))

private theorem BuildN.run {A B : Set (Sig n)} {b nb m mn S} (H : BuildN A B b nb)
    (HS : GateBridgeN.Scheduled n id m mn S) (hA : A ⊆ S) :
    ∃ c ≤ b, ∃ cn ≤ nb, GateBridgeN.Scheduled n id (m + c) (mn + cn) (S ∪ B) := H.2 HS hA

private theorem idle {A B : Set (Sig n)} (h : B ⊆ A) : BuildN A B 0 0 := by
  refine ⟨trivial, ?_⟩
  intro m mn S HS hA
  refine ⟨0, Nat.le_refl _, 0, Nat.le_refl _, ?_⟩
  simpa [Set.union_eq_left.mpr (h.trans hA)] using HS

private theorem relax {A B C D : Set (Sig n)} {b d nb nd : Nat}
    (H : BuildN A B b nb) (hA : A ⊆ C) (hB : D ⊆ B) (h : b ≤ d) (hn : nb ≤ nd) : BuildN C D d nd := by
  refine ⟨trivial, ?_⟩
  intro m mn S HS hC
  obtain ⟨c, hc, cn, hcn, HS'⟩ := H.run HS (hA.trans hC)
  exact ⟨c, hc.trans h, cn, hcn.trans hn, GateBridgeN.restrict HS' (Set.union_subset_union le_rfl hB)⟩

private theorem seq {A B C : Set (Sig n)} {b c nb nc : Nat}
    (H : BuildN A B b nb) (J : BuildN (A ∪ B) C c nc) : BuildN A (B ∪ C) (b + c) (nb + nc) := by
  refine ⟨trivial, ?_⟩
  intro m mn S HS hA
  obtain ⟨d, hd, dn, hdn, K⟩ := H.run HS hA
  obtain ⟨e, he, en, hen, K'⟩ := J.run K (Set.union_subset_union hA le_rfl)
  exact ⟨d + e, Nat.add_le_add hd he, dn + en, Nat.add_le_add hdn hen,
    by simpa [Nat.add_assoc, Set.union_assoc] using K'⟩

private theorem one {A : Set (Sig n)} (op : GateOp) (deps : List (Sig n))
    (hop : op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) (hlen : deps.length ≤ 2)
    (hd : ∀ g ∈ deps, g ∈ A) (f : Sig n)
    (hv : ∀ x, f x = op.eval (deps.map fun g => g x)) :
    BuildN A {f} 1 (GateBridgeN.isNotGate op) := by
  refine ⟨trivial, ?_⟩
  intro m mn S HS hA
  refine ⟨1, le_rfl, GateBridgeN.isNotGate op, le_rfl, ?_⟩
  have h := GateBridgeN.push HS op deps f hop hlen (fun g hg => hA (hd g hg)) hv
  rw [Set.insert_eq] at h
  exact GateBridgeN.restrict h (by intro g hg; exact hg.elim Or.inr Or.inl)

private def ban (f g : Sig n) : Sig n := fun x => f x && g x
private def bor (f g : Sig n) : Sig n := fun x => f x || g x
private def bnt (f : Sig n) : Sig n := fun x => !f x

private theorem andG {A : Set (Sig n)} {f g : Sig n} (hf : f ∈ A) (hg : g ∈ A) :
    BuildN A {ban f g} 1 0 :=
  one .and [f, g] (by simp) (by simp) (by simpa using And.intro hf hg) (ban f g) (by simp [GateOp.eval, ban])

private theorem orG {A : Set (Sig n)} {f g : Sig n} (hf : f ∈ A) (hg : g ∈ A) :
    BuildN A {bor f g} 1 0 :=
  one .or [f, g] (by simp) (by simp) (by simpa using And.intro hf hg) (bor f g) (by simp [GateOp.eval, bor])

private theorem notG {A : Set (Sig n)} {f : Sig n} (hf : f ∈ A) : BuildN A {bnt f} 1 1 :=
  one .not [f] (by simp) (by simp) (by simpa using hf) (bnt f) (by simp [GateOp.eval, bnt])

private theorem constG {A : Set (Sig n)} (b : Bool) : BuildN A {fun _ => b} 1 0 := by
  cases b
  · exact one .or [] (by simp) (by simp) (by simp) (fun _ => false) (by intro; rfl)
  · exact one .and [] (by simp) (by simp) (by simp) (fun _ => true) (by intro; rfl)

private theorem muxG {A : Set (Sig n)} {sw nsw t f : Sig n}
    (hsw : sw ∈ A) (hnsw : nsw ∈ A) (ht : t ∈ A) (hf : f ∈ A) :
    BuildN A {bor (ban sw t) (ban nsw f)} 3 0 := by
  have h1 := andG hsw ht
  have h2 := andG (A := A ∪ {ban sw t}) (Or.inl hnsw) (Or.inl hf)
  have h3 := orG (A := A ∪ ({ban sw t} ∪ {ban nsw f}))
    (f := ban sw t) (g := ban nsw f) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl))
  exact relax (seq (seq h1 h2) h3) le_rfl (Set.singleton_subset_iff.mpr (Or.inr rfl)) le_rfl le_rfl

private theorem listBuild {α : Type*} {A : Set (Sig n)} (xs : List α)
    (F : α → Sig n) (c cn : Nat) (H : ∀ a ∈ xs, BuildN A {F a} c cn) :
    BuildN A {f | ∃ a ∈ xs, f = F a} (xs.length * c) (xs.length * cn) := by
  induction xs with
  | nil =>
    exact relax (idle (A := A) (B := ∅) (by simp)) le_rfl (by simp) (by simp) (by simp)
  | cons a xs ih =>
    have h1 := H a List.mem_cons_self
    have h2 := ih (fun b hb => H b (List.mem_cons_of_mem a hb))
    have h2' := relax h2 (C := A ∪ {F a}) Set.subset_union_left le_rfl le_rfl le_rfl
    refine relax (seq h1 h2') le_rfl ?_ ?_ ?_
    · rintro f ⟨b, hb, rfl⟩
      rcases List.mem_cons.mp hb with rfl | hb
      · exact Or.inl rfl
      · exact Or.inr ⟨b, hb, rfl⟩
    · simp only [List.length_cons]
      rw [Nat.succ_mul xs.length, Nat.add_comm]
    · simp only [List.length_cons]
      rw [Nat.succ_mul xs.length, Nat.add_comm]

private theorem finG {k : Nat} {A : Set (Sig n)} (F : Fin k → Sig n) (c cn : Nat)
    (H : ∀ i, BuildN A {F i} c cn) : BuildN A (Set.range F) (k * c) (k * cn) := by
  have h := listBuild (List.finRange k) F c cn (fun i _ => H i)
  rw [List.length_finRange] at h
  refine relax h le_rfl ?_ le_rfl le_rfl
  rintro _ ⟨i, rfl⟩
  exact ⟨i, List.mem_finRange i, rfl⟩

private theorem andListG {A : Set (Sig n)} (xs : List (Sig n))
    (hxs : ∀ f ∈ xs, f ∈ A) (htrue : (fun _ => true) ∈ A) :
    BuildN A {fun x => xs.all (fun f => f x)} xs.length 0 := by
  induction xs with
  | nil =>
    have he : (fun x : Fin n → Bool => ([] : List (Sig n)).all (fun f => f x)) = (fun _ => true) := rfl
    rw [he]
    exact relax (idle (Set.singleton_subset_iff.mpr htrue)) le_rfl le_rfl (by simp) le_rfl
  | cons a xs ih =>
    have h1 := ih (fun f hf => hxs f (List.mem_cons_of_mem a hf))
    let restSig : Sig n := fun x => xs.all (fun f => f x)
    have h2 := andG (A := A ∪ {restSig}) (Or.inl (hxs a List.mem_cons_self)) (Or.inr rfl)
    have he : ban a restSig = fun x => (a :: xs).all (fun f => f x) := by
      funext x; simp [ban, restSig]
    rw [he] at h2
    refine relax (seq h1 h2) le_rfl (Set.singleton_subset_iff.mpr (Or.inr rfl)) ?_ le_rfl
    simp only [List.length_cons]; omega

private def bitsVal (f : Nat → Bool) : Nat → Nat
  | 0 => 0
  | m + 1 => bitsVal f m + if f m then 2 ^ m else 0

private theorem bitsVal_lt (f : Nat → Bool) : ∀ m, bitsVal f m < 2 ^ m
  | 0 => by simp [bitsVal]
  | m + 1 => by
    have ih := bitsVal_lt f m
    simp only [bitsVal, Nat.pow_succ]
    cases f m <;> simp <;> omega

private theorem bitsVal_testBit (f : Nat → Bool) : ∀ m i, i < m → (bitsVal f m).testBit i = f i
  | 0, _, hi => by omega
  | m + 1, i, hi => by
    simp only [bitsVal]
    have hlt := bitsVal_lt f m
    by_cases him : i = m
    · subst him
      cases hfm : f i
      · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        exact Nat.testBit_lt_two_pow hlt
      · simp only [↓reduceIte]
        rw [Nat.add_comm, Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hlt]
        rfl
    · have him' : i < m := by omega
      cases hfm : f m
      · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        exact bitsVal_testBit f m i him'
      · simp only [↓reduceIte]
        rw [Nat.add_comm, Nat.testBit_two_pow_add_gt him']
        exact bitsVal_testBit f m i him'

private theorem bitsVal_lt_step_dual (f g : Nat → Bool) (m : Nat) :
    decide (bitsVal f (m + 1) < bitsVal g (m + 1)) =
      ((!(f m) && g m) || ((!(f m) || g m) && decide (bitsVal f m < bitsVal g m))) ∧
    decide (bitsVal g (m + 1) ≤ bitsVal f (m + 1)) =
      ((f m && !(g m)) || ((f m || !(g m)) && decide (bitsVal g m ≤ bitsVal f m))) := by
  have hf := bitsVal_lt f m
  have hg := bitsVal_lt g m
  constructor
  · apply Bool.eq_iff_iff.mpr; rw [decide_eq_true_eq]
    simp only [bitsVal, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq]
    cases f m <;> cases g m <;> simp <;> omega
  · apply Bool.eq_iff_iff.mpr; rw [decide_eq_true_eq]
    simp only [bitsVal, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq]
    cases f m <;> cases g m <;> simp <;> omega

private theorem dualStepG {A : Set (Sig n)} {a b p : Sig n}
    (ha : a ∈ A) (hb : b ∈ A) (hp : p ∈ A) :
    BuildN A {bor (ban a b) (ban (bor a b) p)} 4 0 := by
  have h1 := andG ha hb
  have h2 := orG (A := A ∪ {ban a b}) (Or.inl ha) (Or.inl hb)
  have h3 := andG (A := A ∪ ({ban a b} ∪ {bor a b})) (Or.inr (Or.inr rfl)) (Or.inl hp)
  have h4 := orG (A := A ∪ (({ban a b} ∪ {bor a b}) ∪ {ban (bor a b) p}))
    (Or.inr (Or.inl (Or.inl rfl))) (Or.inr (Or.inr rfl))
  exact relax (seq (seq (seq h1 h2) h3) h4) le_rfl (Set.singleton_subset_iff.mpr (Or.inr rfl)) le_rfl le_rfl

private def dualLt (f nf g ng : Nat → Sig n) : Nat → Sig n
  | 0 => fun _ => false
  | m + 1 => bor (ban (nf m) (g m)) (ban (bor (nf m) (g m)) (dualLt f nf g ng m))

private def dualGe (f nf g ng : Nat → Sig n) : Nat → Sig n
  | 0 => fun _ => true
  | m + 1 => bor (ban (f m) (ng m)) (ban (bor (f m) (ng m)) (dualGe f nf g ng m))

private theorem dualLtGe_eval {f nf g ng : Nat → Sig n} (x : Fin n → Bool) (m : Nat)
    (hnf : ∀ i < m, nf i x = !(f i x)) (hng : ∀ i < m, ng i x = !(g i x)) :
    dualLt f nf g ng m x = decide (bitsVal (fun i => f i x) m < bitsVal (fun i => g i x) m) ∧
    dualGe f nf g ng m x = decide (bitsVal (fun i => g i x) m ≤ bitsVal (fun i => f i x) m) := by
  induction m with
  | zero => simp [dualLt, dualGe, bitsVal]
  | succ m ih =>
    have hih := ih (fun i hi => hnf i (by omega)) (fun i hi => hng i (by omega))
    have hst := bitsVal_lt_step_dual (fun i => f i x) (fun i => g i x) m
    have hnf_m := hnf m (by omega)
    have hng_m := hng m (by omega)
    constructor
    · simp only [dualLt, bor, ban, hnf_m, hih.1]
      exact hst.1.symm
    · simp only [dualGe, bor, ban, hng_m, hih.2]
      exact hst.2.symm

private theorem dualLtGeG {A : Set (Sig n)} (f nf g ng : Nat → Sig n) (m : Nat)
    (hf : ∀ i < m, f i ∈ A) (hnf : ∀ i < m, nf i ∈ A)
    (hg : ∀ i < m, g i ∈ A) (hng : ∀ i < m, ng i ∈ A)
    (hfalse : (fun _ => false) ∈ A) (htrue : (fun _ => true) ∈ A) :
    BuildN A ({dualLt f nf g ng m} ∪ {dualGe f nf g ng m}) (8 * m) 0 := by
  induction m with
  | zero =>
    refine relax (idle ?_) le_rfl le_rfl (by simp) le_rfl
    rintro s (rfl | rfl)
    · exact hfalse
    · exact htrue
  | succ m ih =>
    have hprev := ih (fun i hi => hf i (by omega)) (fun i hi => hnf i (by omega))
      (fun i hi => hg i (by omega)) (fun i hi => hng i (by omega))
    have h1 := dualStepG (A := A ∪ ({dualLt f nf g ng m} ∪ {dualGe f nf g ng m}))
      (Or.inl (hnf m (by omega))) (Or.inl (hg m (by omega))) (Or.inr (Or.inl rfl))
    have h2 := dualStepG (A := A ∪ (({dualLt f nf g ng m} ∪ {dualGe f nf g ng m}) ∪ {dualLt f nf g ng (m + 1)}))
      (Or.inl (hf m (by omega))) (Or.inl (hng m (by omega))) (Or.inr (Or.inl (Or.inr rfl)))
    refine relax (seq (seq hprev h1) h2) le_rfl ?_ (by omega) le_rfl
    rintro s (rfl | rfl)
    · exact Or.inl (Or.inr rfl)
    · exact Or.inr rfl

end Build068

namespace Circuit068

open Build068
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover PEqualNP.NotBracket

private def markovNotCount : Nat → Nat
  | 0 => 0
  | L + 1 => 1 + markovNotCount ((L + 1) / 2)

private theorem markovNotCount_le_of_le_pow : ∀ L k, L + 1 ≤ 2 ^ k → markovNotCount L ≤ k := by
  intro L
  induction L using Nat.strong_induction_on with
  | ind L ih =>
    intro k hk
    cases L with
    | zero => simp [markovNotCount]
    | succ L =>
      cases k with
      | zero => simp at hk
      | succ k =>
        simp only [markovNotCount]
        have hhalf : (L + 1) / 2 < L + 1 := Nat.div_lt_self (Nat.succ_pos L) (by omega)
        have hpow : (L + 1) / 2 + 1 ≤ 2 ^ k := by
          rw [Nat.pow_succ] at hk
          omega
        have hih := ih ((L + 1) / 2) hhalf k hpow
        omega

private theorem markovNotCount_le_clog (L : Nat) : markovNotCount L ≤ Nat.clog 2 (L + 1) :=
  markovNotCount_le_of_le_pow L (Nat.clog 2 (L + 1)) (Nat.le_pow_clog (by omega) (L + 1))

private def isDecSorted {I : Nat} (L : Nat) (u : Fin L → Sig I) (x : Fin I → Bool) : Prop :=
  ∀ i j : Fin L, i.val ≤ j.val → u j x = true → u i x = true

private theorem markovInvert {I : Nat} : ∀ (L : Nat) {A : Set (Sig I)} (u : Fin L → Sig I)
    (hu : ∀ j : Fin L, u j ∈ A) (hfalse : (fun _ => false) ∈ A),
    ∃ nu : Fin L → Sig I,
      BuildN A (Set.range nu) (5 * L) (markovNotCount L) ∧
      ∀ x, isDecSorted L u x → ∀ j : Fin L, nu j x = !(u j x) := by
  intro L
  induction L using Nat.strong_induction_on with
  | ind L ih =>
    intro A u hu hfalse
    cases L with
    | zero =>
      refine ⟨fun j => Fin.elim0 j, relax (idle (by simp)) le_rfl le_rfl (by simp) (by simp), ?_⟩
      intro _ _ j; exact Fin.elim0 j
    | succ L' =>
      let L := L' + 1
      let k := L / 2
      have hk_lt : k < L := Nat.div_lt_self (Nat.succ_pos L') (by omega)
      have hmid_lt : k < L' + 1 := hk_lt
      let uk : Sig I := u ⟨k, hmid_lt⟩
      let nk : Sig I := bnt uk
      have Hnk : BuildN A {nk} 1 1 := notG (hu ⟨k, hmid_lt⟩)
      let rightBit : Fin k → Sig I := fun j =>
        if hlt : k + 1 + j.val < L then u ⟨k + 1 + j.val, hlt⟩ else fun _ => false
      let w : Fin k → Sig I := fun j => bor (ban (u ⟨j.val, by omega⟩) nk) (rightBit j)
      have Hw : BuildN (A ∪ {nk}) (Set.range w) (k * 2) 0 := finG w 2 0 fun j => by
        have h1 := andG (A := A ∪ {nk}) (Or.inl (hu ⟨j.val, by omega⟩)) (Or.inr rfl)
        have hrb : rightBit j ∈ A ∪ {nk} ∪ {ban (u ⟨j.val, by omega⟩) nk} := by
          dsimp only [rightBit]
          split
          · exact Or.inl (Or.inl (hu _))
          · exact Or.inl (Or.inl hfalse)
        have h2 := orG (A := (A ∪ {nk}) ∪ {ban (u ⟨j.val, by omega⟩) nk}) (Or.inr rfl) hrb
        exact relax (seq h1 h2) le_rfl (Set.singleton_subset_iff.mpr (Or.inr rfl)) le_rfl le_rfl
      have hw_mem : ∀ j : Fin k, w j ∈ (A ∪ {nk}) ∪ Set.range w := fun j => Or.inr ⟨j, rfl⟩
      obtain ⟨nw, Hnw, hnw_spec⟩ := ih k hk_lt w hw_mem (Or.inl (Or.inl hfalse))
      let A2 := A ∪ ({nk} ∪ Set.range w) ∪ Set.range nw
      let nu : Fin (L' + 1) → Sig I := fun j =>
        if hj : j.val < k then ban (nw ⟨j.val, hj⟩) nk
        else if hje : j.val = k then nk
        else bor (nw ⟨j.val - (k + 1), by have := j.isLt; have hk_def : k = (L' + 1) / 2 := rfl; omega⟩) nk
      have Hnu : BuildN A2 (Set.range nu) (L * 1) 0 := finG nu 1 0 fun j => by
        dsimp only [nu]
        split
        · rename_i hlt
          exact andG (Or.inr ⟨⟨j.val, hlt⟩, rfl⟩) (Or.inl (Or.inr (Or.inl rfl)))
        · split
          · exact relax (idle (Set.singleton_subset_iff.mpr (Or.inl (Or.inr (Or.inl rfl)))))
              le_rfl le_rfl (by omega) le_rfl
          · exact orG (Or.inr ⟨⟨j.val - (k + 1), by have := j.isLt; have hk_def : k = (L' + 1) / 2 := rfl; omega⟩, rfl⟩)
              (Or.inl (Or.inr (Or.inl rfl)))
      have H01 : BuildN A ({nk} ∪ Set.range w) (1 + k * 2) (1 + 0) := seq Hnk Hw
      have H012 : BuildN A (({nk} ∪ Set.range w) ∪ Set.range nw) (1 + k * 2 + 5 * k) (1 + 0 + markovNotCount k) :=
        seq H01 (relax Hnw (by intro s hs; rcases hs with (hs | hs) | hs; exact Or.inl hs; exact Or.inr (Or.inl hs); exact Or.inr (Or.inr hs)) le_rfl le_rfl le_rfl)
      have Htot := seq H012 (relax Hnu (by intro s hs; rcases hs with (hs | hs) | hs; exact Or.inl hs; exact Or.inr (Or.inl hs); exact Or.inr (Or.inr hs)) le_rfl le_rfl le_rfl)
      have hnot_eq : 1 + 0 + markovNotCount k + 0 = markovNotCount (L' + 1) := by
        have hrec : markovNotCount (L' + 1) = 1 + markovNotCount ((L' + 1) / 2) := by
          conv_lhs => rw [markovNotCount]
        rw [hrec]
        have hk_def : k = (L' + 1) / 2 := rfl
        rw [hk_def]
        omega
      have hgate_le : 1 + k * 2 + 5 * k + L * 1 ≤ 5 * (L' + 1) := by
        have hk_def : k = (L' + 1) / 2 := rfl
        dsimp only [L]
        rw [hk_def]
        omega
      refine ⟨nu, relax Htot le_rfl (Set.subset_union_right) hgate_le (by omega), ?_⟩
      intro x hsort
      have hw_sort : isDecSorted k w x := by
        intro i j hij hj_true
        dsimp only [w, bor, ban, nk, bnt, uk] at hj_true ⊢
        cases huk : u ⟨k, hmid_lt⟩ x with
        | false =>
          have hrb_j : rightBit j x = false := by
            dsimp only [rightBit]
            split
            · rename_i hlt
              cases h : u ⟨k + 1 + j.val, hlt⟩ x with
              | false => rfl
              | true =>
                have := hsort ⟨k, hmid_lt⟩ ⟨k + 1 + j.val, hlt⟩ (by dsimp; omega) h
                rw [huk] at this; cases this
            · rfl
          simp only [huk, Bool.not_false, Bool.and_true, hrb_j, Bool.or_false] at hj_true
          have hi_true := hsort ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ hij hj_true
          simp [hi_true]
        | true =>
          simp only [huk, Bool.not_true, Bool.and_false, Bool.false_or] at hj_true ⊢
          dsimp only [rightBit] at hj_true ⊢
          split at hj_true
          · rename_i hlt_j
            have hlt_i : k + 1 + i.val < L := by omega
            simp only [hlt_i, ↓reduceDIte]
            exact hsort ⟨k + 1 + i.val, hlt_i⟩ ⟨k + 1 + j.val, hlt_j⟩ (by dsimp; omega) hj_true
          · cases hj_true
      have hnw := hnw_spec x hw_sort
      intro j
      dsimp only [nu]
      split
      · rename_i hlt
        simp only [ban, hnw ⟨j.val, hlt⟩, w, bor, nk, bnt, uk]
        cases huk : u ⟨k, hmid_lt⟩ x with
        | true =>
          have hjt : u j x = true := hsort j ⟨k, hmid_lt⟩ (by dsimp; omega) huk
          simp [hjt]
        | false =>
          have hrb : rightBit ⟨j.val, hlt⟩ x = false := by
            dsimp only [rightBit]
            split
            · rename_i hlt2
              cases h : u ⟨k + 1 + j.val, hlt2⟩ x with
              | false => rfl
              | true =>
                have := hsort ⟨k, hmid_lt⟩ ⟨k + 1 + j.val, hlt2⟩ (by dsimp; omega) h
                rw [huk] at this; cases this
            · rfl
          have hjeq : (⟨j.val, by omega⟩ : Fin (L' + 1)) = j := Fin.ext rfl
          simp [hrb, hjeq]
      · rename_i hnotlt
        split
        · rename_i heq
          have hjeq : (⟨k, hmid_lt⟩ : Fin (L' + 1)) = j := Fin.ext heq.symm
          simp [nk, bnt, uk, hjeq]
        · rename_i hne
          let idx : Fin k := ⟨j.val - (k + 1), by have := j.isLt; have hk_def : k = (L' + 1) / 2 := rfl; omega⟩
          change bor (nw idx) nk x = !u j x
          simp only [bor, nk, bnt, uk]
          cases huk : u ⟨k, hmid_lt⟩ x with
          | false =>
            have hjf : u j x = false := by
              cases h : u j x with
              | false => rfl
              | true =>
                have := hsort ⟨k, hmid_lt⟩ j (by dsimp; omega) h
                rw [huk] at this; cases this
            simp [hjf]
          | true =>
            have hlt2 : k + 1 + idx.val < L := by have := j.isLt; dsimp [idx, L]; omega
            have hjeq : (⟨k + 1 + idx.val, hlt2⟩ : Fin (L' + 1)) = j := by
              apply Fin.ext; dsimp [idx]; omega
            rw [hnw idx]
            simp [w, bor, ban, nk, bnt, uk, huk, rightBit, hlt2, hjeq]

end Circuit068

end aux.C068

namespace aux.C122

def loc (n : Nat) (hn : 0 < n) (k : Nat) : Fin n := ⟨k % n, Nat.mod_lt _ hn⟩

def cnt (n w : Nat) (hn : 0 < n) (tab : Fin n × (Fin (w+1) → Bool) → Bool) : Nat :=
  ((Finset.univ : Finset (Fin n → Bool)).filter (fun x =>
    ∀ i : Fin n, tab (i, fun j => x (loc n hn (i.val+j.val))) = true)).card

def fval (n w : Nat) (hn : 0 < n) (raw : Fin (n*2^(w+1)) → Bool) : Bool :=
  (((Finset.univ : Finset (Fin n → Bool)).filter (fun x => ∀ i : Fin n,
    (List.ofFn raw).getD (i.val*2^(w+1) +
      ∑ j : Fin (w+1), if x (loc n hn (i.val+j.val)) then 2^j.val else 0) false = true)).card).testBit 0

def pval (w : Nat) (p : Fin (w+1) → Bool) : Nat := ∑ j : Fin (w+1), if p j then 2^j.val else 0

lemma ha_bsum_lt (k : Nat) (p : Fin k → Bool) :
    (∑ j : Fin k, if p j then 2^j.val else 0) < 2^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]
    have h1 := ih (fun j => p j.castSucc)
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [pow_succ]
    split_ifs <;> omega

lemma ha_bsum_bit (k : Nat) (p : Fin k → Bool) (i : Nat) :
    (∑ j : Fin k, if p j then 2^j.val else 0).testBit i =
      if h : i < k then p ⟨i, h⟩ else false := by
  induction k generalizing i with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]
    have h1 := ha_bsum_lt k (fun j => p j.castSucc)
    have h2 := ih (fun j => p j.castSucc)
    simp only [Fin.val_castSucc, Fin.val_last] at h1 h2 ⊢
    have e : (∑ j : Fin k, if p j.castSucc then 2^j.val else 0) +
        (if p (Fin.last k) then 2^k else 0) =
        2^k * (if p (Fin.last k) then 1 else 0) +
          (∑ j : Fin k, if p j.castSucc then 2^j.val else 0) := by
      split_ifs <;> omega
    rw [e, Nat.testBit_two_pow_mul_add _ h1, h2 i]
    by_cases hik : i < k
    · have hik' : i < k+1 := by omega
      rw [if_pos hik, dif_pos hik, dif_pos hik']
      rfl
    · rw [if_neg hik]
      by_cases hik' : i < k+1
      · have hi : i = k := by omega
        subst hi
        rw [dif_pos hik', Nat.sub_self]
        have hl : (⟨i, hik'⟩ : Fin (i+1)) = Fin.last i := rfl
        rw [hl]
        cases p (Fin.last i) <;> simp
      · rw [dif_neg hik']
        have hz : (if p (Fin.last k) then 1 else 0 : Nat).testBit (i - k) = false := by
          apply Nat.testBit_eq_false_of_lt
          have h3 : 2 ≤ 2^(i-k) := by
            calc 2 = 2^1 := by norm_num
              _ ≤ 2^(i-k) := Nat.pow_le_pow_right (by norm_num) (by omega)
          split_ifs <;> omega
        exact hz

lemma ha_bsum_of (k m : Nat) (hm : m < 2^k) :
    (∑ j : Fin k, if m.testBit j.val then 2^j.val else 0) = m := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [ha_bsum_bit k (fun j => m.testBit j.val) i]
  by_cases hik : i < k
  · rw [dif_pos hik]
  · rw [dif_neg hik]
    symm
    apply Nat.testBit_eq_false_of_lt
    calc m < 2^k := hm
      _ ≤ 2^i := Nat.pow_le_pow_right (by norm_num) (by omega)

lemma pval_lt (w : Nat) (p : Fin (w+1) → Bool) : pval w p < 2^(w+1) := by
  exact ha_bsum_lt (w+1) p

lemma enc_bound (n w : Nat) (s : Fin n × (Fin (w+1) → Bool)) :
    s.1.val*2^(w+1) + pval w s.2 < n*2^(w+1) := by
  have h1 := pval_lt w s.2
  have h2 : (s.1.val+1)*2^(w+1) ≤ n*2^(w+1) := Nat.mul_le_mul_right _ s.1.isLt
  rw [Nat.add_mul, Nat.one_mul] at h2
  omega

lemma dec_bound (n w : Nat) (idx : Fin (n*2^(w+1))) : idx.val / 2^(w+1) < n := by
  rw [Nat.div_lt_iff_lt_mul (Nat.pow_pos (by norm_num))]
  exact idx.isLt

def enc (n w : Nat) (s : Fin n × (Fin (w+1) → Bool)) : Fin (n*2^(w+1)) :=
  ⟨s.1.val*2^(w+1) + pval w s.2, enc_bound n w s⟩

def dec (n w : Nat) (idx : Fin (n*2^(w+1))) : Fin n × (Fin (w+1) → Bool) :=
  (⟨idx.val / 2^(w+1), dec_bound n w idx⟩, fun j => (idx.val % 2^(w+1)).testBit j.val)

lemma dec_enc (n w : Nat) (s : Fin n × (Fin (w+1) → Bool)) : dec n w (enc n w s) = s := by
  have hp := pval_lt w s.2
  have hpos : 0 < 2^(w+1) := Nat.pow_pos (by norm_num)
  apply Prod.ext
  · apply Fin.ext
    show (s.1.val*2^(w+1) + pval w s.2) / 2^(w+1) = s.1.val
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt hp, Nat.zero_add]
  · funext j
    show ((s.1.val*2^(w+1) + pval w s.2) % 2^(w+1)).testBit j.val = s.2 j
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hp]
    have h := ha_bsum_bit (w+1) s.2 j.val
    rw [dif_pos j.isLt] at h
    exact h

lemma enc_dec (n w : Nat) (idx : Fin (n*2^(w+1))) : enc n w (dec n w idx) = idx := by
  have hpos : 0 < 2^(w+1) := Nat.pow_pos (by norm_num)
  apply Fin.ext
  show idx.val / 2^(w+1) * 2^(w+1) + pval w (fun j => (idx.val % 2^(w+1)).testBit j.val) = idx.val
  have h : pval w (fun j => (idx.val % 2^(w+1)).testBit j.val) = idx.val % 2^(w+1) :=
    ha_bsum_of (w+1) _ (Nat.mod_lt _ hpos)
  rw [h]
  exact Nat.div_add_mod' _ _

lemma ha_getD (N : Nat) (raw : Fin N → Bool) (k : Nat) (h : k < N) :
    (List.ofFn raw).getD k false = raw ⟨k, h⟩ := by
  simp [List.getD_eq_getElem?_getD, h]

lemma fval_tab (n w : Nat) (hn : 0 < n) (tab : Fin n × (Fin (w+1) → Bool) → Bool) :
    fval n w hn (fun idx => tab (dec n w idx)) = (cnt n w hn tab).testBit 0 := by
  unfold fval cnt
  congr 2
  apply Finset.filter_congr
  intro x _
  apply forall_congr'
  intro i
  have hb := enc_bound n w (i, fun j => x (loc n hn (i.val+j.val)))
  have hg := ha_getD _ (fun idx => tab (dec n w idx)) _ hb
  have hd := dec_enc n w (i, fun j => x (loc n hn (i.val+j.val)))
  have he : (⟨i.val*2^(w+1) + pval w (fun j => x (loc n hn (i.val+j.val))), hb⟩ :
      Fin (n*2^(w+1))) = enc n w (i, fun j => x (loc n hn (i.val+j.val))) := rfl
  rw [he] at hg
  simp only [hd] at hg
  have hs : (∑ j : Fin (w+1), if x (loc n hn (i.val+j.val)) then 2^j.val else 0) =
      pval w (fun j => x (loc n hn (i.val+j.val))) := rfl
  rw [hs, hg]

def win (n w : Nat) (hn : 0 < n) (x : Fin n → Bool) (i : Fin n) : Fin (w+1) → Bool :=
  fun j => x (loc n hn (i.val + j.val))

lemma fval_enc (n w : Nat) (hn : 0 < n) (raw : Fin (n*2^(w+1)) → Bool) :
    fval n w hn raw = ((Finset.univ.filter (fun x : Fin n → Bool =>
      ∀ i : Fin n, raw (enc n w (i, win n w hn x i)) = true)).card).testBit 0 := by
  unfold fval
  congr 2
  apply Finset.filter_congr
  intro x _
  apply forall_congr'
  intro i
  have hb := enc_bound n w (i, win n w hn x i)
  have hg := ha_getD _ raw _ hb
  have hs : (∑ j : Fin (w+1), if x (loc n hn (i.val+j.val)) then 2^j.val else 0) =
      pval w (win n w hn x i) := rfl
  rw [hs, hg]
  rfl

end aux.C122

namespace aux.G

open PEqualNP.CircuitLowerBounds
open PEqualNP.MetaComplexity (FanInTwo)
open PEqualNP.MetaComplexity.NestedCover (ReadsBack)
open PEqualNP.NotBracket (notCount)
open PEqualNP.Outside.L_clb_118.aux.C068
open PEqualNP.Outside.L_clb_118.aux.C068.Build068
open PEqualNP.Outside.L_clb_118.aux.C068.Circuit068

section generic

variable {n : Nat}

theorem relaxA {A B D : Set (Sig n)} {b nb : Nat} (H : BuildN A B b nb) (hD : D ⊆ A ∪ B) :
    BuildN A D b nb := by
  refine ⟨trivial, ?_⟩
  intro m mn S HS hA
  obtain ⟨c, hc, cn, hcn, HS'⟩ := H.run HS hA
  refine ⟨c, hc, cn, hcn, GateBridgeN.restrict HS' ?_⟩
  intro g hg
  rcases hg with hg | hg
  · exact Or.inl hg
  · rcases hD hg with h | h
    · exact Or.inl (hA h)
    · exact Or.inr h

theorem orListG {A : Set (Sig n)} (xs : List (Sig n))
    (hxs : ∀ f ∈ xs, f ∈ A) (hfalse : (fun _ => false) ∈ A) :
    BuildN A {fun x => xs.any (fun f => f x)} xs.length 0 := by
  induction xs with
  | nil =>
    have he : (fun x : Fin n → Bool => ([] : List (Sig n)).any (fun f => f x)) =
        (fun _ => false) := rfl
    rw [he]
    exact relax (idle (Set.singleton_subset_iff.mpr hfalse)) le_rfl le_rfl (by simp) le_rfl
  | cons a xs ih =>
    have h1 := ih (fun f hf => hxs f (List.mem_cons_of_mem a hf))
    let restSig : Sig n := fun x => xs.any (fun f => f x)
    have h2 := orG (A := A ∪ {restSig}) (Or.inl (hxs a List.mem_cons_self)) (Or.inr rfl)
    have he : bor a restSig = fun x => (a :: xs).any (fun f => f x) := by
      funext x; simp [bor, restSig]
    rw [he] at h2
    refine relax (seq h1 h2) le_rfl (Set.singleton_subset_iff.mpr (Or.inr rfl)) ?_ le_rfl
    simp only [List.length_cons]; omega

theorem listSetG {α : Type*} {A : Set (Sig n)} (xs : List α)
    (F : α → Set (Sig n)) (c cn : Nat) (H : ∀ a ∈ xs, BuildN A (F a) c cn) :
    BuildN A {f | ∃ a ∈ xs, f ∈ F a} (xs.length * c) (xs.length * cn) := by
  induction xs with
  | nil =>
    refine relax (idle (A := A) (B := ∅) (by simp)) le_rfl ?_ (by simp) (by simp)
    intro f hf
    simp at hf
  | cons a xs ih =>
    have h1 := H a List.mem_cons_self
    have h2 := ih (fun b hb => H b (List.mem_cons_of_mem a hb))
    have h2' := relax h2 (C := A ∪ F a) Set.subset_union_left le_rfl le_rfl le_rfl
    refine relax (seq h1 h2') le_rfl ?_ ?_ ?_
    · rintro f ⟨b, hb, hf⟩
      rcases List.mem_cons.mp hb with rfl | hb
      · exact Or.inl hf
      · exact Or.inr ⟨b, hb, hf⟩
    · simp only [List.length_cons]
      rw [Nat.succ_mul xs.length, Nat.add_comm]
    · simp only [List.length_cons]
      rw [Nat.succ_mul xs.length, Nat.add_comm]

theorem finSetG {k : Nat} {A : Set (Sig n)} (F : Fin k → Set (Sig n)) (c cn : Nat)
    (H : ∀ i, BuildN A (F i) c cn) : BuildN A {f | ∃ i, f ∈ F i} (k * c) (k * cn) := by
  have h := listSetG (List.finRange k) F c cn (fun i _ => H i)
  rw [List.length_finRange] at h
  refine relax h le_rfl ?_ le_rfl le_rfl
  rintro f ⟨i, hi⟩
  exact ⟨i, List.mem_finRange i, hi⟩

def cntL : List (Sig n) → (Fin n → Bool) → Nat
  | [], _ => 0
  | f :: fs, x => cntL fs x + (if f x = true then 1 else 0)

theorem cntL_le : ∀ (fs : List (Sig n)) (x : Fin n → Bool), cntL fs x ≤ fs.length
  | [], _ => by simp [cntL]
  | f :: fs, x => by
    have := cntL_le fs x
    simp only [cntL, List.length_cons]
    split <;> omega

theorem cntL_ofFn_sum : ∀ (N : Nat) (g : Fin N → Sig n) (x : Fin n → Bool),
    cntL (List.ofFn g) x = ∑ i : Fin N, (if g i x = true then 1 else 0)
  | 0, g, x => by simp [cntL]
  | N + 1, g, x => by
    rw [List.ofFn_succ, cntL, cntL_ofFn_sum N (fun i => g i.succ) x, Fin.sum_univ_succ,
      Nat.add_comm]

theorem cntL_ofFn (N : Nat) (g : Fin N → Sig n) (x : Fin n → Bool) :
    cntL (List.ofFn g) x = ((Finset.univ : Finset (Fin N)).filter (fun i => g i x = true)).card := by
  rw [cntL_ofFn_sum, Finset.card_filter]

def thr : List (Sig n) → Nat → Sig n
  | [], k => fun _ => decide (k = 0)
  | _ :: _, 0 => fun _ => true
  | f :: fs, k + 1 => bor (thr fs (k + 1)) (ban f (thr fs k))

theorem thr_eval : ∀ (fs : List (Sig n)) (k : Nat) (x : Fin n → Bool),
    thr fs k x = decide (k ≤ cntL fs x)
  | [], k, x => by
    simp only [thr, cntL]
    by_cases hk : k = 0 <;> simp [hk]
  | f :: fs, 0, x => by simp [thr]
  | f :: fs, k + 1, x => by
    have h1 := thr_eval fs (k + 1) x
    have h0 := thr_eval fs k x
    show (thr fs (k + 1) x || (f x && thr fs k x)) = decide (k + 1 ≤ cntL fs x + (if f x = true then 1 else 0))
    rw [h1, h0]
    cases f x
    · simp
    · rw [if_pos rfl]
      apply Bool.eq_iff_iff.mpr
      simp only [Bool.true_and, Bool.or_eq_true, decide_eq_true_eq]
      omega

theorem thrG {A : Set (Sig n)} (htrue : (fun _ => true) ∈ A) (hfalse : (fun _ => false) ∈ A) :
    ∀ (fs : List (Sig n)), (∀ f ∈ fs, f ∈ A) → ∀ K : Nat,
      BuildN A {g | ∃ k ≤ K, g = thr fs k} (2 * fs.length * K) 0
  | [], _, K => by
    refine relax (idle ?_) le_rfl le_rfl (by simp) le_rfl
    rintro g ⟨k, -, rfl⟩
    by_cases hk : k = 0
    · subst hk
      have : thr ([] : List (Sig n)) 0 = fun _ => true := by funext x; simp [thr]
      rw [this]; exact htrue
    · have : thr ([] : List (Sig n)) k = fun _ => false := by funext x; simp [thr, hk]
      rw [this]; exact hfalse
  | f :: fs, hfs, K => by
    have hf : f ∈ A := hfs f List.mem_cons_self
    have H1 := thrG htrue hfalse fs (fun g hg => hfs g (List.mem_cons_of_mem f hg)) K
    let P : Set (Sig n) := {g | ∃ k ≤ K, g = thr fs k}
    let T' : Fin K → Sig n := fun i => thr (f :: fs) (i.val + 1)
    have H2 : BuildN (A ∪ P) (Set.range T') (K * 2) 0 := finG T' 2 0 (fun i => by
      have ha := andG (A := A ∪ P) (f := f) (g := thr fs i.val) (Or.inl hf)
        (Or.inr ⟨i.val, by omega, rfl⟩)
      have hb := orG (A := (A ∪ P) ∪ {ban f (thr fs i.val)}) (f := thr fs (i.val + 1))
        (g := ban f (thr fs i.val)) (Or.inl (Or.inr ⟨i.val + 1, by omega, rfl⟩)) (Or.inr rfl)
      refine relax (seq ha hb) le_rfl ?_ le_rfl le_rfl
      intro g hg
      rw [Set.mem_singleton_iff.mp hg]
      exact Or.inr rfl)
    have H3 := seq H1 H2
    refine relaxA (relax H3 le_rfl le_rfl ?_ (by omega)) ?_
    · simp only [List.length_cons]
      apply Nat.le_of_eq
      ring
    · rintro g ⟨k, hk, rfl⟩
      cases k with
      | zero => exact Or.inl htrue
      | succ k => exact Or.inr (Or.inr ⟨⟨k, by omega⟩, rfl⟩)

theorem negThrG {A : Set (Sig n)} (fs : List (Sig n)) (a L : Nat)
    (hu : ∀ j < L, thr fs (a + 1 + j) ∈ A) (hfalse : (fun _ => false) ∈ A) :
    ∃ nu : Fin L → Sig n, BuildN A (Set.range nu) (5 * L) (markovNotCount L) ∧
      ∀ (j : Fin L) x, nu j x = !(thr fs (a + 1 + j.val) x) := by
  obtain ⟨nu, H, hnu⟩ := markovInvert L (A := A) (fun j : Fin L => thr fs (a + 1 + j.val))
    (fun j => hu j.val j.isLt) hfalse
  refine ⟨nu, H, fun j x => hnu x ?_ j⟩
  intro i j hij hj
  dsimp only at hj ⊢
  rw [thr_eval] at hj ⊢
  simp only [decide_eq_true_eq] at hj ⊢
  omega

def eqSig (fs : List (Sig n)) (a : Nat) {L : Nat} (nu : Fin L → Sig n) (k : Nat) : Sig n :=
  if h : k - a < L then ban (thr fs k) (nu ⟨k - a, h⟩) else thr fs k

theorem eqSig_eval (fs : List (Sig n)) (a : Nat) {L : Nat} (hL : L = fs.length - a)
    (nu : Fin L → Sig n) (hnu : ∀ (j : Fin L) x, nu j x = !(thr fs (a + 1 + j.val) x))
    (k : Nat) (hak : a ≤ k) (hk : k ≤ fs.length) (x : Fin n → Bool) :
    eqSig fs a nu k x = decide (cntL fs x = k) := by
  have hc := cntL_le fs x
  unfold eqSig
  split
  · rename_i h
    have e : a + 1 + (k - a) = k + 1 := by omega
    show (thr fs k x && nu ⟨k - a, h⟩ x) = _
    rw [hnu, thr_eval, thr_eval]
    simp only [e]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not]
    omega
  · rename_i h
    rw [thr_eval]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    omega

theorem eqG {A : Set (Sig n)} (fs : List (Sig n)) (a : Nat) {L : Nat} (nu : Fin L → Sig n)
    (k : Nat) (hthr : thr fs k ∈ A) (hnu : ∀ j, nu j ∈ A) : BuildN A {eqSig fs a nu k} 1 0 := by
  unfold eqSig
  split
  · exact andG hthr (hnu _)
  · exact relax (idle (Set.singleton_subset_iff.mpr hthr)) le_rfl le_rfl (by omega) le_rfl

end generic

end aux.G

namespace aux.G

open PEqualNP.CircuitLowerBounds
open PEqualNP.MetaComplexity (FanInTwo)
open PEqualNP.MetaComplexity.NestedCover (ReadsBack)
open PEqualNP.NotBracket (notCount)
open PEqualNP.Outside.L_clb_118.aux.C068
open PEqualNP.Outside.L_clb_118.aux.C068.Build068
open PEqualNP.Outside.L_clb_118.aux.C068.Circuit068

section rail

variable {n : Nat}

def wval (gs : List Gate) {L : Nat} (v : Fin L → Sig n) (j : Nat) : Sig n :=
  fun x => ((Circuit.mk gs 0).wires (List.ofFn (fun i => v i x))).getD j false

theorem wires_eq_evalWires (gs : List Gate) (o : Nat) (W : List Bool) :
    (Circuit.mk gs o).wires W = C062.evalWires gs W := rfl

theorem evalWires_prefix (gs1 gs2 : List Gate) (W : List Bool) (i : Nat)
    (hi : i < W.length + gs1.length) :
    (C062.evalWires (gs1 ++ gs2) W).getD i false = (C062.evalWires gs1 W).getD i false := by
  induction gs2 using List.reverseRecOn with
  | nil => simp
  | append_singleton gs2 g ih =>
    rw [← List.append_assoc,
      C062.evalWires_snoc_old _ _ _ (by simp only [List.length_append]; omega), ih]

theorem wires_gate (gs : List Gate) (W : List Bool) (t : Nat) (ht : t < gs.length) :
    (C062.evalWires gs W).getD (W.length + t) false =
      (gs[t]).op.eval ((gs[t]).inputs.map
        (fun i => (C062.evalWires (gs.take t) W).getD i false)) := by
  have hsplit : gs = (gs.take t ++ [gs[t]]) ++ gs.drop (t + 1) := by
    rw [List.append_assoc, List.singleton_append, ← List.drop_eq_getElem_cons ht,
      List.take_append_drop]
  have htl : (gs.take t).length = t := by simp; omega
  have e1 : (C062.evalWires gs W).getD (W.length + t) false =
      (C062.evalWires ((gs.take t ++ [gs[t]]) ++ gs.drop (t + 1)) W).getD (W.length + t) false := by
    rw [← hsplit]
  rw [e1, evalWires_prefix _ _ _ _ (by simp only [List.length_append, List.length_singleton, htl]; omega)]
  have h3 := C062.evalWires_snoc_last (gs.take t) (gs[t]) W
  rw [htl] at h3
  exact h3

theorem wval_input (gs : List Gate) {L : Nat} (v : Fin L → Sig n) (j : Nat) (hj : j < L) :
    wval gs v j = v ⟨j, hj⟩ := by
  funext x
  unfold wval
  rw [wires_eq_evalWires]
  have h := evalWires_prefix [] gs (List.ofFn (fun i => v i x)) j (by simp; omega)
  simp only [List.nil_append] at h
  rw [h]
  exact C122.ha_getD L (fun i => v i x) j hj

theorem wval_gate (gs : List Gate) {L : Nat} (v : Fin L → Sig n) (t : Nat) (ht : t < gs.length)
    (hin : ∀ i ∈ (gs[t]).inputs, i < L + t) :
    wval gs v (L + t) = fun x => (gs[t]).op.eval ((gs[t]).inputs.map (fun i => wval gs v i x)) := by
  funext x
  have hW : (List.ofFn (fun i => v i x)).length = L := List.length_ofFn
  have h := wires_gate gs (List.ofFn (fun i => v i x)) t ht
  rw [hW] at h
  show ((Circuit.mk gs 0).wires (List.ofFn (fun i => v i x))).getD (L + t) false = _
  rw [wires_eq_evalWires, h]
  congr 1
  apply List.map_congr_left
  intro i hi
  have h2 := evalWires_prefix (gs.take t) (gs.drop t) (List.ofFn (fun i => v i x)) i (by
    rw [hW]
    have := hin i hi
    simp only [List.length_take]
    omega)
  rw [List.take_append_drop] at h2
  exact h2.symm

theorem railStep {A : Set (Sig n)} (V : Sig n) (op : GateOp) (ins : List Nat) (val : Nat → Sig n)
    (hop : op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) (hlen : ins.length ≤ 2)
    (hV : V = fun x => op.eval (ins.map (fun i => val i x)))
    (hm : ∀ i ∈ ins, val i ∈ A ∧ bnt (val i) ∈ A)
    (htrue : (fun _ => true) ∈ A) (hfalse : (fun _ => false) ∈ A) :
    BuildN A {f | f = V ∨ f = bnt V} 2 0 := by
  have idle2 : ∀ W : Sig n, V = W → W ∈ A → bnt W ∈ A → BuildN A {f | f = V ∨ f = bnt V} 2 0 := by
    intro W hW h1 h2
    rw [hW]
    refine relax (idle ?_) le_rfl le_rfl (by omega) le_rfl
    rintro f (rfl | rfl)
    · exact h1
    · exact h2
  have hbT : bnt (fun _ : Fin n → Bool => true) = fun _ => false := rfl
  have hbF : bnt (fun _ : Fin n → Bool => false) = fun _ => true := rfl
  have hbb : ∀ f : Sig n, bnt (bnt f) = f := fun f => by funext x; simp [bnt]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩
  · rcases hop with rfl | rfl | rfl
    · exact idle2 (fun _ => true) (by rw [hV]; funext x; rfl) htrue (by rw [hbT]; exact hfalse)
    · exact idle2 (fun _ => false) (by rw [hV]; funext x; rfl) hfalse (by rw [hbF]; exact htrue)
    · exact idle2 (fun _ => true) (by rw [hV]; funext x; rfl) htrue (by rw [hbT]; exact hfalse)
  · have ha := hm a (by simp)
    rcases hop with rfl | rfl | rfl
    · exact idle2 (val a) (by rw [hV]; funext x; simp [GateOp.eval]) ha.1 ha.2
    · exact idle2 (val a) (by rw [hV]; funext x; simp [GateOp.eval]) ha.1 ha.2
    · exact idle2 (bnt (val a)) (by rw [hV]; funext x; simp [GateOp.eval, bnt]) ha.2
        (by rw [hbb]; exact ha.1)
  · have ha := hm a (by simp)
    have hb := hm b (by simp)
    rcases hop with rfl | rfl | rfl
    · have e1 : V = ban (val a) (val b) := by rw [hV]; funext x; simp [GateOp.eval, ban]
      have e2 : bnt (ban (val a) (val b)) = bor (bnt (val a)) (bnt (val b)) := by
        funext x; simp [bnt, ban, bor]
      rw [e1, e2]
      have h1 := andG (A := A) ha.1 hb.1
      have h2 := orG (A := A ∪ {ban (val a) (val b)}) (Or.inl ha.2) (Or.inl hb.2)
      refine relax (seq h1 h2) le_rfl ?_ (by omega) le_rfl
      rintro f (rfl | rfl)
      · exact Or.inl rfl
      · exact Or.inr rfl
    · have e1 : V = bor (val a) (val b) := by rw [hV]; funext x; simp [GateOp.eval, bor]
      have e2 : bnt (bor (val a) (val b)) = ban (bnt (val a)) (bnt (val b)) := by
        funext x; simp [bnt, ban, bor]
      rw [e1, e2]
      have h1 := orG (A := A) ha.1 hb.1
      have h2 := andG (A := A ∪ {bor (val a) (val b)}) (Or.inl ha.2) (Or.inl hb.2)
      refine relax (seq h1 h2) le_rfl ?_ (by omega) le_rfl
      rintro f (rfl | rfl)
      · exact Or.inl rfl
      · exact Or.inr rfl
    · exact idle2 (bnt (val a)) (by rw [hV]; funext x; simp [GateOp.eval, bnt]) ha.2
        (by rw [hbb]; exact ha.1)
  · simp at hlen

theorem dualRail {A : Set (Sig n)} (gs : List Gate) {L : Nat} (v : Fin L → Sig n)
    (hfan : FanInTwo ⟨gs, 0⟩) (hrb : ReadsBack L ⟨gs, 0⟩)
    (hv : ∀ i, v i ∈ A) (hnv : ∀ i, bnt (v i) ∈ A)
    (htrue : (fun _ => true) ∈ A) (hfalse : (fun _ => false) ∈ A) :
    BuildN A {f | ∃ j < L + gs.length, f = wval gs v j ∨ f = bnt (wval gs v j)}
      (2 * gs.length) 0 := by
  have key : ∀ t, t ≤ gs.length →
      BuildN A {f | ∃ j < L + t, f = wval gs v j ∨ f = bnt (wval gs v j)} (2 * t) 0 := by
    intro t
    induction t with
    | zero =>
      intro _
      refine relax (idle ?_) le_rfl le_rfl (by omega) le_rfl
      rintro f ⟨j, hj, rfl | rfl⟩
      · rw [wval_input gs v j (by omega)]; exact hv _
      · rw [wval_input gs v j (by omega)]; exact hnv _
    | succ t ih =>
      intro ht
      have ht' : t < gs.length := by omega
      have H0 := ih (by omega)
      have hg : gs[t] ∈ gs := List.getElem_mem ht'
      have hgf := hfan (gs[t]) hg
      have hin : ∀ i ∈ (gs[t]).inputs, i < L + t := by
        intro i hi
        have h := hrb t ht' i (by
          show i ∈ (gs.getD t ⟨GateOp.or, []⟩).inputs
          rw [List.getD_eq_getElem _ _ ht']
          exact hi)
        exact h
      have hW := wval_gate gs v t ht' hin
      have step := railStep (A := A ∪ {f | ∃ j < L + t, f = wval gs v j ∨ f = bnt (wval gs v j)})
        (wval gs v (L + t)) (gs[t]).op (gs[t]).inputs (wval gs v) hgf.1 hgf.2 hW
        (fun i hi => ⟨Or.inr ⟨i, hin i hi, Or.inl rfl⟩, Or.inr ⟨i, hin i hi, Or.inr rfl⟩⟩)
        (Or.inl htrue) (Or.inl hfalse)
      refine relax (seq H0 step) le_rfl ?_ (by omega) (by omega)
      rintro f ⟨j, hj, hf⟩
      by_cases hjt : j < L + t
      · exact Or.inl ⟨j, hjt, hf⟩
      · have hjL : j = L + t := by omega
        subst hjL
        exact Or.inr hf
  exact key gs.length le_rfl

end rail

section io

variable {I : Nat}

def inp (a : Fin I) : Sig I := fun x => x a

theorem startS : GateBridgeN.Scheduled I id 0 0 (Set.range (inp (I := I))) :=
  GateBridgeN.start inp (fun _ _ => rfl)

theorem constsG : BuildN (Set.range (inp (I := I))) ({fun _ => false} ∪ {fun _ => true}) 2 0 :=
  relax (seq (constG false) (constG true)) le_rfl le_rfl (by omega) le_rfl

theorem extract {B : Set (Sig I)} {b nb : Nat} (H : BuildN (Set.range (inp (I := I))) B b nb)
    {D : Nat} (dig : Fin D → Sig I) (hdig : ∀ d, dig d ∈ B) :
    ∃ (gs : List Gate) (out : Fin D → Nat), FanInTwo ⟨gs, 0⟩ ∧ ReadsBack I ⟨gs, 0⟩ ∧
      (∀ d, out d < I + gs.length) ∧
      (∀ d x, ((Circuit.mk gs 0).wires (List.ofFn x)).getD (out d) false = dig d x) ∧
      notCount ⟨gs, 0⟩ ≤ nb ∧ gs.length ≤ b := by
  obtain ⟨c, hc, cn, hcn, HS⟩ := H.run startS le_rfl
  obtain ⟨gs, hlen, hnc, hrb, hfan, hw⟩ := HS
  have hex : ∀ d, ∃ i, i < I + gs.length ∧
      ∀ x, ((Circuit.mk gs 0).wires (List.ofFn x)).getD i false = dig d x := by
    intro d
    obtain ⟨i, hi, hv⟩ := hw (dig d) (Or.inr (hdig d))
    exact ⟨i, by omega, fun x => hv x⟩
  choose out hout hval using hex
  exact ⟨gs, out, hfan, hrb, hout, hval, by omega, by omega⟩

end io

theorem getD_true_lt {l : List Bool} {j : Nat} (h : l.getD j false = true) : j < l.length := by
  by_contra hj
  rw [C062.getD_of_le _ _ (by omega)] at h
  exact Bool.noConfusion h

theorem chainBound {I L : Nat} (C : Circuit) (hC : FanInTwo C)
    (raws : Fin (L + 1) → (Fin I → Bool))
    (hmono : ∀ (t : Fin L) (a : Fin I), raws t.castSucc a = true → raws t.succ a = true)
    (D : Finset (Fin L))
    (hD : ∀ t ∈ D, ∃ j, (C.wires (List.ofFn (raws t.castSucc))).getD j false = true ∧
        (C.wires (List.ofFn (raws t.succ))).getD j false = false) :
    D.card + 1 ≤ 2 ^ notCount C := by
  have hb := C062.markov_drops_bound (I := I) (fun t => List.ofFn (raws t)) (fun t => by simp)
    (fun t w hw h => by
      rw [C122.ha_getD I _ w hw] at h ⊢
      exact hmono t ⟨w, hw⟩ h) C.gates (fun g hg => by
        have h := hC g hg
        refine ⟨?_, h.2⟩
        have h1 := h.1
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h1
        exact h1)
  have hsub : D ⊆ C062.drops (I := I) (fun t => List.ofFn (raws t)) C.gates := by
    intro t ht
    obtain ⟨j, h1, h2⟩ := hD t ht
    simp only [C062.drops, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨j, ?_, h1, h2⟩
    have h3 := getD_true_lt h1
    rw [GateBridgeN.wireLength] at h3
    simpa using h3
  have h4 := Finset.card_le_card hsub
  have hnc : notCount ⟨C.gates, 0⟩ = notCount C := rfl
  rw [hnc] at hb
  omega

end aux.G

namespace aux.G

open PEqualNP.CircuitLowerBounds
open PEqualNP.MetaComplexity (FanInTwo)
open PEqualNP.MetaComplexity.NestedCover (ReadsBack)
open PEqualNP.NotBracket (notCount)
open PEqualNP.Outside.L_clb_118.aux.C068
open PEqualNP.Outside.L_clb_118.aux.C068.Build068
open PEqualNP.Outside.L_clb_118.aux.C068.Circuit068

def tot (n w : Nat) (hn : 0 < n) (raw : Fin (n*2^(w+1)) → Bool) : Nat :=
  ((Finset.univ : Finset (Fin n → Bool)).filter (fun x => ∀ i : Fin n,
    (List.ofFn raw).getD (i.val*2^(w+1) +
      ∑ j : Fin (w+1), if x (C122.loc n hn (i.val+j.val)) then 2^j.val else 0) false = true)).card

theorem tot_enc (n w : Nat) (hn : 0 < n) (raw : Fin (n*2^(w+1)) → Bool) :
    tot n w hn raw = ((Finset.univ : Finset (Fin n → Bool)).filter (fun x =>
      ∀ i : Fin n, raw (C122.enc n w (i, C122.win n w hn x i)) = true)).card := by
  unfold tot
  congr 1
  apply Finset.filter_congr
  intro x _
  apply forall_congr'
  intro i
  have hb := C122.enc_bound n w (i, C122.win n w hn x i)
  have hg := C122.ha_getD _ raw _ hb
  have hs : (∑ j : Fin (w+1), if x (C122.loc n hn (i.val+j.val)) then 2^j.val else 0) =
      C122.pval w (C122.win n w hn x i) := rfl
  rw [hs, hg]
  rfl

theorem tot_tab (n w : Nat) (hn : 0 < n) (tab : Fin n × (Fin (w+1) → Bool) → Bool) :
    tot n w hn (fun idx => tab (C122.dec n w idx)) = C122.cnt n w hn tab := by
  rw [tot_enc]
  unfold C122.cnt
  congr 1
  apply Finset.filter_congr
  intro x _
  apply forall_congr'
  intro i
  rw [C122.dec_enc]
  rfl

def xz (n : Nat) (z : Fin (2^n)) : Fin n → Bool := fun k => z.val.testBit k.val

def zx (n : Nat) (x : Fin n → Bool) : Fin (2^n) :=
  ⟨∑ k : Fin n, if x k then 2^k.val else 0, C122.ha_bsum_lt n x⟩

theorem xz_zx (n : Nat) (x : Fin n → Bool) : xz n (zx n x) = x := by
  funext k
  show (∑ j : Fin n, if x j then 2^j.val else 0).testBit k.val = x k
  rw [C122.ha_bsum_bit n x k.val, dif_pos k.isLt]

theorem zx_xz (n : Nat) (z : Fin (2^n)) : zx n (xz n z) = z :=
  Fin.ext (C122.ha_bsum_of n z.val z.isLt)

theorem card_xz (n : Nat) (Q : (Fin n → Bool) → Prop) [DecidablePred Q] :
    ((Finset.univ : Finset (Fin (2^n))).filter (fun z => Q (xz n z))).card =
      ((Finset.univ : Finset (Fin n → Bool)).filter Q).card := by
  apply Finset.card_nbij' (xz n) (zx n)
  · intro z hz
    rw [Finset.mem_coe, Finset.mem_filter] at hz ⊢
    exact ⟨Finset.mem_univ _, hz.2⟩
  · intro x hx
    rw [Finset.mem_coe, Finset.mem_filter] at hx ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [xz_zx]
    exact hx.2
  · intro z _
    exact zx_xz n z
  · intro x _
    exact xz_zx n x

theorem card_lt (M t : Nat) (ht : t ≤ M) :
    ((Finset.univ : Finset (Fin M)).filter (fun k => k.val < t)).card = t := by
  have h : ((Finset.univ : Finset (Fin M)).filter (fun k => k.val < t)).map Fin.valEmbedding =
      Finset.range t := by
    ext m
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Fin.valEmbedding_apply, Finset.mem_range]
    constructor
    · rintro ⟨k, hk, rfl⟩
      exact hk
    · intro hm
      exact ⟨⟨m, by omega⟩, hm, rfl⟩
  rw [← Finset.card_map, h, Finset.card_range]

theorem all_ofFn {I N : Nat} (g : Fin N → Sig I) (x : Fin I → Bool) :
    (List.ofFn g).all (fun f => f x) = decide (∀ i, g i x = true) := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.all_eq_true, List.mem_ofFn, decide_eq_true_eq]
  constructor
  · intro h i
    exact h (g i) ⟨i, rfl⟩
  · rintro h f ⟨i, rfl⟩
    exact h i

theorem any_ofFn {I N : Nat} (g : Fin N → Sig I) (x : Fin I → Bool) :
    (List.ofFn g).any (fun f => f x) = decide (∃ i, g i x = true) := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true, List.mem_ofFn, decide_eq_true_eq]
  constructor
  · rintro ⟨f, ⟨i, rfl⟩, h⟩
    exact ⟨i, h⟩
  · rintro ⟨i, h⟩
    exact ⟨g i, ⟨i, rfl⟩, h⟩

def e0 (n : Nat) (i : Fin n) (b : Bool) : Fin (n*2^(0+1)) := C122.enc n 0 (i, fun _ => b)

theorem e0_val (n : Nat) (i : Fin n) (b : Bool) :
    (e0 n i b).val = i.val * 2 + (if b then 1 else 0) := by
  show i.val * 2^(0+1) + C122.pval 0 (fun _ => b) = _
  unfold C122.pval
  rw [Fin.sum_univ_one]
  cases b <;> simp

theorem win0 (n : Nat) (hn : 0 < n) (x : Fin n → Bool) (i : Fin n) :
    C122.win n 0 hn x i = fun _ => x i := by
  funext j
  have hj : j.val = 0 := by have := j.isLt; omega
  show x (C122.loc n hn (i.val + j.val)) = x i
  congr 1
  apply Fin.ext
  show (i.val + j.val) % n = i.val
  rw [hj, Nat.add_zero, Nat.mod_eq_of_lt i.isLt]

theorem tot0 (n : Nat) (hn : 0 < n) (raw : Fin (n*2^(0+1)) → Bool) :
    tot n 0 hn raw = ∏ i : Fin n,
      ((if raw (e0 n i true) then 1 else 0) + (if raw (e0 n i false) then 1 else 0)) := by
  rw [tot_enc]
  have h : ((Finset.univ : Finset (Fin n → Bool)).filter (fun x =>
      ∀ i : Fin n, raw (C122.enc n 0 (i, C122.win n 0 hn x i)) = true)) =
      Fintype.piFinset (fun i => (Finset.univ : Finset Bool).filter
        (fun b => raw (e0 n i b) = true)) := by
    ext x
    rw [Finset.mem_filter, Fintype.mem_piFinset]
    constructor
    · rintro ⟨-, h⟩ i
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      have h1 := h i
      rw [win0] at h1
      exact h1
    · intro h
      refine ⟨Finset.mem_univ _, fun i => ?_⟩
      have h1 := (Finset.mem_filter.mp (h i)).2
      rw [win0]
      exact h1
  rw [h, Fintype.card_piFinset]
  apply Finset.prod_congr rfl
  intro i _
  rw [Finset.card_filter, Fintype.sum_bool]

theorem testBit_prod2 (n : Nat) (p q : Fin n → Bool) (k : Nat) :
    (∏ i : Fin n, ((if p i then 1 else 0) + (if q i then 1 else 0))).testBit k =
      (decide (∀ i, (p i || q i) = true) &&
        decide (((Finset.univ : Finset (Fin n)).filter
          (fun i => (p i && q i) = true)).card = k)) := by
  by_cases h : ∀ i, (p i || q i) = true
  · have e : (∏ i : Fin n, ((if p i then 1 else 0) + (if q i then 1 else 0))) =
        ∏ i : Fin n, (if (p i && q i) = true then 2 else 1) := by
      apply Finset.prod_congr rfl
      intro i _
      have := h i
      cases hp : p i <;> cases hq : q i <;> simp_all
    rw [e, Finset.prod_ite, Finset.prod_const_one, Nat.mul_one, Finset.prod_const,
      Nat.testBit_two_pow, decide_eq_true h, Bool.true_and]
  · have h' : ∃ i, (p i || q i) = false := by
      push_neg at h
      obtain ⟨i, hi⟩ := h
      exact ⟨i, by simpa using hi⟩
    obtain ⟨i, hi⟩ := h'
    have hz : (∏ i : Fin n, ((if p i then 1 else 0) + (if q i then 1 else 0))) = 0 := by
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      cases hp : p i <;> cases hq : q i <;> simp_all
    rw [hz, Nat.zero_testBit, decide_eq_false h]
    rfl

theorem tot0_testBit (n : Nat) (hn : 0 < n) (raw : Fin (n*2^(0+1)) → Bool) (k : Nat) :
    (tot n 0 hn raw).testBit k =
      (decide (∀ i, (raw (e0 n i true) || raw (e0 n i false)) = true) &&
        decide (((Finset.univ : Finset (Fin n)).filter
          (fun i => (raw (e0 n i true) && raw (e0 n i false)) = true)).card = k)) := by
  rw [tot0]
  exact testBit_prod2 n _ _ k

def raw0 (n t : Nat) : Fin (n*2^(0+1)) → Bool :=
  fun a => decide (a.val % 2 = 0) || decide (a.val / 2 < t)

theorem raw0_true (n t : Nat) (i : Fin n) : raw0 n t (e0 n i true) = decide (i.val < t) := by
  unfold raw0
  rw [e0_val]
  have h1 : ¬ ((i.val * 2 + (if true = true then 1 else 0)) % 2 = 0) := by
    rw [if_pos rfl]; omega
  have h2 : (i.val * 2 + (if true = true then 1 else 0)) / 2 = i.val := by
    rw [if_pos rfl]; omega
  rw [h2, decide_eq_false h1, Bool.false_or]

theorem raw0_false (n t : Nat) (i : Fin n) : raw0 n t (e0 n i false) = true := by
  unfold raw0
  rw [e0_val]
  have h1 : (i.val * 2 + (if false = true then 1 else 0)) % 2 = 0 := by simp
  rw [decide_eq_true h1, Bool.true_or]

theorem raw0_mono (n t : Nat) (a : Fin (n*2^(0+1))) (h : raw0 n t a = true) :
    raw0 n (t + 1) a = true := by
  unfold raw0 at h ⊢
  simp only [Bool.or_eq_true, decide_eq_true_eq] at h ⊢
  omega

theorem chain0_testBit (n : Nat) (hn : 0 < n) (t : Nat) (ht : t ≤ n) (k : Nat) :
    (tot n 0 hn (raw0 n t)).testBit k = decide (t = k) := by
  rw [tot0_testBit]
  have h1 : ∀ i : Fin n, (raw0 n t (e0 n i true) || raw0 n t (e0 n i false)) = true := by
    intro i
    rw [raw0_false, Bool.or_true]
  have h2 : ((Finset.univ : Finset (Fin n)).filter
      (fun i => (raw0 n t (e0 n i true) && raw0 n t (e0 n i false)) = true)).card = t := by
    have e : ((Finset.univ : Finset (Fin n)).filter
        (fun i => (raw0 n t (e0 n i true) && raw0 n t (e0 n i false)) = true)) =
        (Finset.univ : Finset (Fin n)).filter (fun k => k.val < t) := by
      apply Finset.filter_congr
      intro i _
      rw [raw0_true, raw0_false, Bool.and_true, decide_eq_true_eq]
    rw [e, card_lt n t ht]
  rw [decide_eq_true h1, h2, Bool.true_and]

theorem lb_zero (n : Nat) (hn : 0 < n) (C : Circuit) (hC : FanInTwo C)
    (hpar : ∀ raw : Fin (n*2^(0+1)) → Bool,
      C.eval (List.ofFn raw) = (tot n 0 hn raw).testBit 0) :
    1 ≤ notCount C := by
  have h := chainBound (L := 1) C hC (fun t => raw0 n t.val)
    (fun t a ha => raw0_mono n t.val a ha) {0} (by
      intro t ht
      rw [Finset.mem_singleton] at ht
      subst ht
      refine ⟨C.output, ?_, ?_⟩
      · have h0 := hpar (raw0 n 0)
        rw [chain0_testBit n hn 0 (by omega) 0] at h0
        exact h0
      · have h0 := hpar (raw0 n 1)
        rw [chain0_testBit n hn 1 (by omega) 0] at h0
        exact h0)
  rw [Finset.card_singleton] at h
  by_contra hc
  have h0 : notCount C = 0 := by omega
  rw [h0] at h
  simp at h

theorem digits_lb_zero (n : Nat) (hn : 0 < n) (C : Circuit) (out : Fin (n+1) → Nat)
    (hC : FanInTwo C)
    (hdig : ∀ (raw : Fin (n*2^(0+1)) → Bool) (digit : Fin (n+1)),
      (C.wires (List.ofFn raw)).getD (out digit) false = (tot n 0 hn raw).testBit digit.val) :
    Nat.clog 2 (n+1) ≤ notCount C := by
  have h := chainBound (L := n) C hC (fun t => raw0 n t.val)
    (fun t a ha => raw0_mono n t.val a ha) Finset.univ (by
      intro t _
      refine ⟨out ⟨t.val, by omega⟩, ?_, ?_⟩
      · show (C.wires (List.ofFn (raw0 n t.castSucc.val))).getD (out ⟨t.val, _⟩) false = true
        rw [hdig, chain0_testBit n hn _ (by rw [Fin.coe_castSucc]; omega)]
        simp [Fin.coe_castSucc]
      · show (C.wires (List.ofFn (raw0 n t.succ.val))).getD (out ⟨t.val, _⟩) false = false
        rw [hdig, chain0_testBit n hn _ (by rw [Fin.val_succ]; omega)]
        simp [Fin.val_succ])
  rw [Finset.card_univ, Fintype.card_fin] at h
  exact Nat.clog_le_of_le_pow h

theorem parity_ub_zero (n : Nat) (hn : 0 < n) :
    ∃ C : Circuit, FanInTwo C ∧
      (∀ raw : Fin (n*2^(0+1)) → Bool, C.eval (List.ofFn raw) = (tot n 0 hn raw).testBit 0) ∧
      notCount C ≤ 1 := by
  let z : Fin n → Sig (n*2^(0+1)) := fun i => bor (inp (e0 n i true)) (inp (e0 n i false))
  let y : Fin n → Sig (n*2^(0+1)) := fun i => ban (inp (e0 n i true)) (inp (e0 n i false))
  let A0 : Set (Sig (n*2^(0+1))) := Set.range inp
  let cF : Sig (n*2^(0+1)) := fun _ => false
  let cT : Sig (n*2^(0+1)) := fun _ => true
  let A1 := A0 ∪ ({cF} ∪ {cT})
  have hF1 : cF ∈ A1 := Or.inr (Or.inl rfl)
  have hT1 : cT ∈ A1 := Or.inr (Or.inr rfl)
  have H1 : BuildN A0 ({cF} ∪ {cT}) 2 0 := constsG
  have Hz : BuildN A1 (Set.range z) (n * 1) 0 :=
    finG z 1 0 (fun i => orG (Or.inl ⟨_, rfl⟩) (Or.inl ⟨_, rfl⟩))
  let A2 := A1 ∪ Set.range z
  have Hy : BuildN A2 (Set.range y) (n * 1) 0 :=
    finG y 1 0 (fun i => andG (Or.inl (Or.inl ⟨_, rfl⟩)) (Or.inl (Or.inl ⟨_, rfl⟩)))
  let A3 := A2 ∪ Set.range y
  let Z : Sig (n*2^(0+1)) := fun x => (List.ofFn z).all (fun f => f x)
  have HZ : BuildN A3 {Z} n 0 := by
    have h := andListG (A := A3) (List.ofFn z) (by
      intro f hf
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hf
      exact Or.inl (Or.inr ⟨i, rfl⟩)) (Or.inl (Or.inl hT1))
    rw [List.length_ofFn] at h
    exact h
  let A4 := A3 ∪ {Z}
  let Y : Sig (n*2^(0+1)) := fun x => (List.ofFn y).any (fun f => f x)
  have HY : BuildN A4 {Y} n 0 := by
    have h := orListG (A := A4) (List.ofFn y) (by
      intro f hf
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hf
      exact Or.inl (Or.inr ⟨i, rfl⟩)) (Or.inl (Or.inl (Or.inl hF1)))
    rw [List.length_ofFn] at h
    exact h
  let A5 := A4 ∪ {Y}
  have HN : BuildN A5 {bnt Y} 1 1 := notG (Or.inr rfl)
  let A6 := A5 ∪ {bnt Y}
  have HP : BuildN A6 {ban Z (bnt Y)} 1 0 := andG (Or.inl (Or.inl (Or.inr rfl))) (Or.inr rfl)
  have Htot := seq H1 (seq Hz (seq Hy (seq HZ (seq HY (seq HN HP)))))
  obtain ⟨gs, out, hfan, hrb, hout, hval, hnc, hlen⟩ := extract Htot (D := 1)
    (fun _ => ban Z (bnt Y)) (fun _ => Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))
  refine ⟨⟨gs, out 0⟩, hfan, fun raw => ?_, ?_⟩
  · show ((Circuit.mk gs 0).wires (List.ofFn raw)).getD (out 0) false = _
    rw [hval 0 raw, tot0_testBit]
    have hY : (List.ofFn y).any (fun f => f raw) = !(decide (((Finset.univ : Finset (Fin n)).filter
        (fun i => (raw (e0 n i true) && raw (e0 n i false)) = true)).card = 0)) := by
      rw [any_ofFn]
      by_cases hex : ∃ i, y i raw = true
      · obtain ⟨i, hi⟩ := hex
        have hne : ((Finset.univ : Finset (Fin n)).filter
            (fun i => (raw (e0 n i true) && raw (e0 n i false)) = true)).card ≠ 0 := by
          apply Finset.card_ne_zero.mpr
          exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
        rw [decide_eq_true ⟨i, hi⟩, decide_eq_false hne]
        rfl
      · have he : ((Finset.univ : Finset (Fin n)).filter
            (fun i => (raw (e0 n i true) && raw (e0 n i false)) = true)).card = 0 := by
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro i _ hi
          exact hex ⟨i, hi⟩
        rw [decide_eq_false hex, decide_eq_true he]
        rfl
    show ((List.ofFn z).all (fun f => f raw) && !((List.ofFn y).any (fun f => f raw))) = _
    rw [all_ofFn, hY, Bool.not_not]
    rfl
  · show notCount ⟨gs, 0⟩ ≤ 1
    omega

theorem ub_zero (n : Nat) (hn : 0 < n) :
    ∃ (C : Circuit) (out : Fin (n+1) → Nat), FanInTwo C ∧ ReadsBack (n*2^(0+1)) C ∧
      C.output = out 0 ∧ (∀ pos, out pos < n*2^(0+1) + C.size) ∧
      (∀ (raw : Fin (n*2^(0+1)) → Bool) (digit : Fin (n+1)),
        (C.wires (List.ofFn raw)).getD (out digit) false = (tot n 0 hn raw).testBit digit.val) ∧
      notCount C ≤ Nat.clog 2 (n+1) ∧
      C.size ≤ 2 + (n * 1 + (n * 1 + (n + (2 * n * n + (5 * n + ((n + 1) * 1 + (n + 1) * 1)))))) := by
  let z : Fin n → Sig (n*2^(0+1)) := fun i => bor (inp (e0 n i true)) (inp (e0 n i false))
  let y : Fin n → Sig (n*2^(0+1)) := fun i => ban (inp (e0 n i true)) (inp (e0 n i false))
  let A0 : Set (Sig (n*2^(0+1))) := Set.range inp
  let cF : Sig (n*2^(0+1)) := fun _ => false
  let cT : Sig (n*2^(0+1)) := fun _ => true
  let A1 := A0 ∪ ({cF} ∪ {cT})
  have hF1 : cF ∈ A1 := Or.inr (Or.inl rfl)
  have hT1 : cT ∈ A1 := Or.inr (Or.inr rfl)
  have H1 : BuildN A0 ({cF} ∪ {cT}) 2 0 := constsG
  have Hz : BuildN A1 (Set.range z) (n * 1) 0 :=
    finG z 1 0 (fun i => orG (Or.inl ⟨_, rfl⟩) (Or.inl ⟨_, rfl⟩))
  let A2 := A1 ∪ Set.range z
  have Hy : BuildN A2 (Set.range y) (n * 1) 0 :=
    finG y 1 0 (fun i => andG (Or.inl (Or.inl ⟨_, rfl⟩)) (Or.inl (Or.inl ⟨_, rfl⟩)))
  let A3 := A2 ∪ Set.range y
  let Z : Sig (n*2^(0+1)) := fun x => (List.ofFn z).all (fun f => f x)
  have HZ : BuildN A3 {Z} n 0 := by
    have h := andListG (A := A3) (List.ofFn z) (by
      intro f hf
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hf
      exact Or.inl (Or.inr ⟨i, rfl⟩)) (Or.inl (Or.inl hT1))
    rw [List.length_ofFn] at h
    exact h
  let A4 := A3 ∪ {Z}
  let ys := List.ofFn y
  have hys : ys.length = n := List.length_ofFn
  have HT : BuildN A4 {g | ∃ k ≤ n, g = thr ys k} (2 * n * n) 0 := by
    have h := thrG (A := A4) (Or.inl (Or.inl (Or.inl hT1))) (Or.inl (Or.inl (Or.inl hF1))) ys (by
      intro f hf
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hf
      exact Or.inl (Or.inr ⟨i, rfl⟩)) n
    rw [hys] at h
    exact h
  let A5 := A4 ∪ {g | ∃ k ≤ n, g = thr ys k}
  obtain ⟨nu, Hnu, hnu⟩ := negThrG (A := A5) ys 0 n
    (fun j hj => Or.inr ⟨0 + 1 + j, by omega, rfl⟩) (Or.inl (Or.inl (Or.inl (Or.inl hF1))))
  let A6 := A5 ∪ Set.range nu
  let E' : Fin (n+1) → Sig (n*2^(0+1)) := fun k => eqSig ys 0 nu k.val
  have HE : BuildN A6 (Set.range E') ((n+1) * 1) 0 :=
    finG E' 1 0 (fun k => eqG ys 0 nu k.val (Or.inl (Or.inr ⟨k.val, by omega, rfl⟩))
      (fun j => Or.inr ⟨j, rfl⟩))
  let A7 := A6 ∪ Set.range E'
  let dig : Fin (n+1) → Sig (n*2^(0+1)) := fun k => ban Z (E' k)
  have HD : BuildN A7 (Set.range dig) ((n+1) * 1) 0 :=
    finG dig 1 0 (fun k => andG (Or.inl (Or.inl (Or.inl (Or.inr rfl)))) (Or.inr ⟨k, rfl⟩))
  have Htot := seq H1 (seq Hz (seq Hy (seq HZ (seq HT (seq Hnu (seq HE HD))))))
  obtain ⟨gs, out, hfan, hrb, hout, hval, hnc, hlen⟩ := extract Htot dig
    (fun k => Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨k, rfl⟩)))))))
  refine ⟨⟨gs, out 0⟩, out, hfan, hrb, rfl, hout, ?_, ?_, ?_⟩
  · intro raw digit
    show ((Circuit.mk gs 0).wires (List.ofFn raw)).getD (out digit) false = _
    rw [hval digit raw, tot0_testBit]
    have hE := eqSig_eval ys 0 (by rw [hys, Nat.sub_zero]) nu hnu digit.val (Nat.zero_le _)
      (by rw [hys]; omega) raw
    show ((List.ofFn z).all (fun f => f raw) && eqSig ys 0 nu digit.val raw) = _
    rw [hE, all_ofFn, cntL_ofFn]
    rfl
  · show notCount ⟨gs, 0⟩ ≤ _
    have := markovNotCount_le_clog n
    omega
  · show gs.length ≤ _
    omega

theorem ub_small (n w : Nat) (hn : 0 < n) :
    ∃ (C : Circuit) (out : Fin (n+1) → Nat), FanInTwo C ∧ ReadsBack (n*2^(w+1)) C ∧
      C.output = out 0 ∧ (∀ pos, out pos < n*2^(w+1) + C.size) ∧
      (∀ (raw : Fin (n*2^(w+1)) → Bool) (digit : Fin (n+1)),
        (C.wires (List.ofFn raw)).getD (out digit) false = (tot n w hn raw).testBit digit.val) ∧
      notCount C ≤ n ∧
      C.size ≤ 2 + (2^n * n + (2 * 2^n * 2^n + (5 * (2^n - 1) + (2^n * 1 + (n + 1) * 2^n)))) := by
  let inW : Fin (2^n) → Fin n → Fin (n*2^(w+1)) := fun z i =>
    C122.enc n w (i, C122.win n w hn (xz n z) i)
  let viab : Fin (2^n) → Sig (n*2^(w+1)) := fun z x =>
    (List.finRange n).all (fun i => x (inW z i))
  let A0 : Set (Sig (n*2^(w+1))) := Set.range inp
  let cF : Sig (n*2^(w+1)) := fun _ => false
  let cT : Sig (n*2^(w+1)) := fun _ => true
  let A1 := A0 ∪ ({cF} ∪ {cT})
  have hF1 : cF ∈ A1 := Or.inr (Or.inl rfl)
  have hT1 : cT ∈ A1 := Or.inr (Or.inr rfl)
  have H1 : BuildN A0 ({cF} ∪ {cT}) 2 0 := constsG
  have Hv : BuildN A1 (Set.range viab) (2^n * n) 0 := finG viab n 0 (fun z => by
    let xs : List (Sig (n*2^(w+1))) := (List.finRange n).map (fun i => inp (inW z i))
    have hlen : xs.length = n := by simp [xs]
    have hxs : ∀ f ∈ xs, f ∈ A1 := by
      intro f hf
      rcases List.mem_map.mp hf with ⟨i, _, rfl⟩
      exact Or.inl ⟨inW z i, rfl⟩
    have hb := andListG xs hxs hT1
    have he : (fun x => xs.all (fun f => f x)) = viab z := by
      funext x
      simp only [xs, viab, List.all_map]
      rfl
    rw [he, hlen] at hb
    exact hb)
  let A2 := A1 ∪ Set.range viab
  let fs := List.ofFn viab
  have hfs : fs.length = 2^n := List.length_ofFn
  have HT : BuildN A2 {g | ∃ k ≤ 2^n, g = thr fs k} (2 * 2^n * 2^n) 0 := by
    have h := thrG (A := A2) (Or.inl hT1) (Or.inl hF1) fs (by
      intro f hf
      obtain ⟨z, rfl⟩ := List.mem_ofFn.mp hf
      exact Or.inr ⟨z, rfl⟩) (2^n)
    rw [hfs] at h
    exact h
  let A3 := A2 ∪ {g | ∃ k ≤ 2^n, g = thr fs k}
  obtain ⟨nu, Hnu, hnu⟩ := negThrG (A := A3) fs 1 (2^n - 1)
    (fun j hj => Or.inr ⟨1 + 1 + j, by omega, rfl⟩) (Or.inl (Or.inl hF1))
  let A4 := A3 ∪ Set.range nu
  let E' : Fin (2^n) → Sig (n*2^(w+1)) := fun i => eqSig fs 1 nu (i.val + 1)
  have HE : BuildN A4 (Set.range E') (2^n * 1) 0 :=
    finG E' 1 0 (fun i => eqG fs 1 nu (i.val + 1) (Or.inl (Or.inr ⟨i.val + 1, by omega, rfl⟩))
      (fun j => Or.inr ⟨j, rfl⟩))
  let A5 := A4 ∪ Set.range E'
  let dig : Fin (n+1) → Sig (n*2^(w+1)) := fun d x =>
    (((List.finRange (2^n)).filter (fun i => (i.val + 1).testBit d.val)).map E').any (fun f => f x)
  have HD : BuildN A5 (Set.range dig) ((n+1) * 2^n) 0 := finG dig (2^n) 0 (fun d => by
    let xs := ((List.finRange (2^n)).filter (fun i => (i.val + 1).testBit d.val)).map E'
    have hb := orListG (A := A5) xs (by
      intro f hf
      rcases List.mem_map.mp hf with ⟨i, _, rfl⟩
      exact Or.inr ⟨i, rfl⟩) (Or.inl (Or.inl (Or.inl (Or.inl hF1))))
    have hlen : xs.length ≤ 2^n := by
      simp only [xs, List.length_map]
      calc _ ≤ (List.finRange (2^n)).length := List.length_filter_le _ _
        _ = 2^n := List.length_finRange
    exact relax hb le_rfl le_rfl hlen le_rfl)
  have Htot := seq H1 (seq Hv (seq HT (seq Hnu (seq HE HD))))
  obtain ⟨gs, out, hfan, hrb, hout, hval, hnc, hlen⟩ := extract Htot dig
    (fun d => Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨d, rfl⟩)))))
  have hcnt : ∀ x, cntL fs x = tot n w hn x := by
    intro x
    rw [cntL_ofFn, tot_enc,
      ← card_xz n (fun x' => ∀ i : Fin n, x (C122.enc n w (i, C122.win n w hn x' i)) = true)]
    congr 1
    apply Finset.filter_congr
    intro z _
    simp only [viab, List.all_eq_true, List.mem_finRange, true_implies]
    rfl
  have hdigv : ∀ (d : Fin (n+1)) x, dig d x = (cntL fs x).testBit d.val := by
    intro d x
    have hc := cntL_le fs x
    rw [hfs] at hc
    have hE : ∀ i : Fin (2^n), E' i x = decide (cntL fs x = i.val + 1) := fun i =>
      eqSig_eval fs 1 (by rw [hfs]) nu hnu (i.val + 1) (by omega) (by rw [hfs]; omega) x
    apply Bool.eq_iff_iff.mpr
    simp only [dig, List.any_eq_true, List.mem_map, List.mem_filter, List.mem_finRange, true_and]
    constructor
    · rintro ⟨f, ⟨i, hi, rfl⟩, hf⟩
      rw [hE] at hf
      have h1 := of_decide_eq_true hf
      rw [h1]
      exact hi
    · intro h
      have hpos : 1 ≤ cntL fs x := by
        rcases Nat.eq_zero_or_pos (cntL fs x) with h0 | h0
        · rw [h0, Nat.zero_testBit] at h
          exact absurd h (by simp)
        · exact h0
      refine ⟨E' ⟨cntL fs x - 1, by omega⟩, ⟨⟨cntL fs x - 1, by omega⟩, ?_, rfl⟩, ?_⟩
      · show (cntL fs x - 1 + 1).testBit d.val = true
        rw [Nat.sub_add_cancel hpos]
        exact h
      · rw [hE]
        simp only [decide_eq_true_eq]
        omega
  refine ⟨⟨gs, out 0⟩, out, hfan, hrb, rfl, hout, ?_, ?_, ?_⟩
  · intro raw digit
    show ((Circuit.mk gs 0).wires (List.ofFn raw)).getD (out digit) false = _
    rw [hval digit raw, hdigv, hcnt]
  · show notCount ⟨gs, 0⟩ ≤ n
    have h1 := markovNotCount_le_clog (2^n - 1)
    have h2 : 2^n - 1 + 1 = 2^n := Nat.sub_add_cancel (Nat.one_le_two_pow)
    rw [h2, Nat.clog_pow 2 n (by norm_num)] at h1
    omega
  · show gs.length ≤ _
    omega

theorem invG (I : Nat) :
    ∃ neg : Fin I → Sig I,
      BuildN (Set.range (inp (I := I)) ∪ ({fun _ => false} ∪ {fun _ => true})) (Set.range neg)
        (2 * I * I + (5 * I + I * (2 * I * I + (I * 1 + I)))) (markovNotCount I) ∧
      ∀ e x, neg e x = !(x e) := by
  let cF : Sig I := fun _ => false
  let cT : Sig I := fun _ => true
  let A1 : Set (Sig I) := Set.range inp ∪ ({cF} ∪ {cT})
  have hF1 : cF ∈ A1 := Or.inr (Or.inl rfl)
  have hT1 : cT ∈ A1 := Or.inr (Or.inr rfl)
  let fs : List (Sig I) := List.ofFn (inp (I := I))
  have hfs : fs.length = I := List.length_ofFn
  have HT : BuildN A1 {g | ∃ k ≤ I, g = thr fs k} (2 * I * I) 0 := by
    have h := thrG hT1 hF1 fs (by
      intro f hf
      obtain ⟨a, rfl⟩ := List.mem_ofFn.mp hf
      exact Or.inl ⟨a, rfl⟩) I
    rw [hfs] at h
    exact h
  let A2 := A1 ∪ {g | ∃ k ≤ I, g = thr fs k}
  obtain ⟨nu, Hnu, hnu⟩ := negThrG (A := A2) fs 0 I
    (fun j hj => Or.inr ⟨0 + 1 + j, by omega, rfl⟩) (Or.inl hF1)
  let A3 := A2 ∪ Set.range nu
  let fse : Fin I → List (Sig I) := fun e => List.ofFn (fun a => if a = e then cF else inp a)
  let neg : Fin I → Sig I := fun e x =>
    (List.ofFn (fun k : Fin I => ban (thr (fse e) k.val) (nu k))).any (fun f => f x)
  have Hneg : BuildN A3 (Set.range neg) (I * (2 * I * I + (I * 1 + I))) 0 :=
    finG neg _ 0 (fun e => by
      have hfse : (fse e).length = I := List.length_ofFn
      have Ht : BuildN A3 {g | ∃ k ≤ I, g = thr (fse e) k} (2 * I * I) 0 := by
        have h := thrG (A := A3) (Or.inl (Or.inl hT1)) (Or.inl (Or.inl hF1)) (fse e) (by
          intro f hf
          obtain ⟨a, rfl⟩ := List.mem_ofFn.mp hf
          by_cases ha : a = e
          · rw [if_pos ha]
            exact Or.inl (Or.inl hF1)
          · rw [if_neg ha]
            exact Or.inl (Or.inl (Or.inl ⟨a, rfl⟩))) I
        rw [hfse] at h
        exact h
      let B := {g | ∃ k ≤ I, g = thr (fse e) k}
      let ands : Fin I → Sig I := fun k => ban (thr (fse e) k.val) (nu k)
      have Ha : BuildN (A3 ∪ B) (Set.range ands) (I * 1) 0 :=
        finG ands 1 0 (fun k => andG (Or.inr ⟨k.val, by omega, rfl⟩) (Or.inl (Or.inr ⟨k, rfl⟩)))
      have Ho : BuildN ((A3 ∪ B) ∪ Set.range ands) {neg e} I 0 := by
        have h := orListG (A := (A3 ∪ B) ∪ Set.range ands) (List.ofFn ands) (by
          intro f hf
          obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hf
          exact Or.inr ⟨k, rfl⟩) (Or.inl (Or.inl (Or.inl (Or.inl hF1))))
        rw [List.length_ofFn] at h
        exact h
      exact relax (seq Ht (seq Ha Ho)) le_rfl (by intro f hf; exact Or.inr (Or.inr hf))
        (by omega) (by omega))
  refine ⟨neg, relax (seq HT (seq Hnu Hneg)) le_rfl (by intro f hf; exact Or.inr (Or.inr hf))
    (by omega) (by omega), ?_⟩
  intro e x
  let S := (Finset.univ : Finset (Fin I)).filter (fun a => x a = true)
  have hc : cntL fs x = S.card := cntL_ofFn I inp x
  have hce : cntL (fse e) x = (S.erase e).card := by
    rw [cntL_ofFn]
    congr 1
    ext a
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
    by_cases ha : a = e
    · subst ha
      simp [cF]
    · simp [ha, inp]
  show (List.ofFn (fun k : Fin I => ban (thr (fse e) k.val) (nu k))).any (fun f => f x) = !(x e)
  rw [any_ofFn]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq, ban, Bool.and_eq_true, hnu, thr_eval, Bool.not_eq_true',
    decide_eq_false_iff_not, hc, hce]
  constructor
  · rintro ⟨k, hk1, hk2⟩
    by_contra hxe
    have hxe' : x e = true := by simpa using hxe
    have hmem : e ∈ S := by simp [S, hxe']
    have h1 := Finset.card_erase_of_mem hmem
    have hpos : 0 < S.card := Finset.card_pos.mpr ⟨e, hmem⟩
    omega
  · intro hxe
    have hnm : e ∉ S := by simp [S, hxe]
    rw [Finset.erase_eq_of_notMem hnm]
    have hlt : S.card < I := by
      have hss : S ⊂ Finset.univ :=
        Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, fun h => hnm (h ▸ Finset.mem_univ e)⟩
      have := Finset.card_lt_card hss
      simpa using this
    exact ⟨⟨S.card, hlt⟩, le_rfl, by show ¬ (0 + 1 + S.card ≤ S.card); omega⟩

theorem arith_U (n w M b : Nat) (hw : 0 < w) (hJ : 2^(min n (w+1)) ≤ M)
    (hK : min (2^n) (n*2^w) ≤ 64*M) (hM : M/2 + 1 ≤ 2^b) :
    min n (Nat.clog 2 (n * 2^(min n (w+1)) + 1)) ≤ b + 8 := by
  by_contra hcon
  have hu9 : b + 9 ≤ min n (Nat.clog 2 (n * 2^(min n (w+1)) + 1)) := by omega
  obtain ⟨u, hu⟩ : ∃ u, u = min n (Nat.clog 2 (n * 2^(min n (w+1)) + 1)) := ⟨_, rfl⟩
  rw [← hu] at hu9
  have hun : u ≤ n := by rw [hu]; exact min_le_left _ _
  have huc : u ≤ Nat.clog 2 (n * 2^(min n (w+1)) + 1) := by rw [hu]; exact min_le_right _ _
  have h1 : 2^(u-1) < n * 2^(min n (w+1)) + 1 := Nat.pow_lt_of_lt_clog (by omega)
  have key : 2^(u-8) ≤ M := by
    by_cases hwn : w + 1 ≤ n
    · have hmin : min n (w+1) = w + 1 := min_eq_right hwn
      rw [hmin] at h1
      have e1 : 2^(u-1) = 2 * 2^(u-2) := by
        rw [← pow_succ']; congr 1; omega
      have e2 : n * 2^(w+1) = 2 * (n * 2^w) := by ring
      have h2 : 2^(u-2) ≤ n * 2^w := by omega
      have h3 : 2^(u-2) ≤ 2^n := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h4 : 2^(u-2) ≤ min (2^n) (n*2^w) := le_min h3 h2
      have e3 : 2^(u-2) = 64 * 2^(u-8) := by
        rw [show (64:ℕ) = 2^6 by norm_num, ← pow_add]; congr 1; omega
      omega
    · have hmin : min n (w+1) = n := min_eq_left (by omega)
      rw [hmin] at hJ
      have : 2^(u-8) ≤ 2^n := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
  have e4 : 2^(u-8) = 2 * 2^(u-9) := by
    rw [← pow_succ']; congr 1; omega
  have h5 : 2^(u-9) ≤ M / 2 := by omega
  have h6 : 2^(u-9) < 2^b := by omega
  have h7 : u - 9 < b := by
    by_contra h8
    have : 2^b ≤ 2^(u-9) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  omega

theorem arith_full (n b : Nat) (hn : 0 < n) (h : 2^n / 2 + 1 ≤ 2^b) : n ≤ b := by
  by_contra hc
  have e : 2^n = 2 * 2^(n-1) := by rw [← pow_succ']; congr 1; omega
  have h1 : 2^b ≤ 2^(n-1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  omega

end aux.G

namespace aux.G

open PEqualNP.CircuitLowerBounds
open PEqualNP.MetaComplexity (FanInTwo)
open PEqualNP.MetaComplexity.NestedCover (ReadsBack)
open PEqualNP.NotBracket (notCount)
open PEqualNP.Outside.L_clb_118.aux.C068
open PEqualNP.Outside.L_clb_118.aux.C068.Build068
open PEqualNP.Outside.L_clb_118.aux.C068.Circuit068

theorem lb_pos (n w : Nat) (hn : 0 < n) (hw : 0 < w) (C : Circuit) (hC : FanInTwo C)
    (hpar : ∀ raw : Fin (n*2^(w+1)) → Bool,
      C.eval (List.ofFn raw) = (tot n w hn raw).testBit 0) :
    ∃ M : Nat, 2^(min n (w+1)) ≤ M ∧ min (2^n) (n*2^w) ≤ 64*M ∧ (n ≤ w+1 → M = 2^n) ∧
      M / 2 + 1 ≤ 2 ^ notCount C := by
  obtain ⟨M, base, port, code, fixed, hJ, hK, -, hport, hcode, hbf, hfc, hfull, hsol⟩ :=
    PEqualNP.Outside.L_clb_118.aux.C826 n w hn hw
  beta_reduce at hsol
  refine ⟨M, hJ, hK, fun h => (hfull h).1, ?_⟩
  let en : Nat → Finset (Fin M) := fun t => Finset.univ.filter (fun k : Fin M => k.val < t)
  let tab : Nat → (Fin n × (Fin (w+1) → Bool)) → Bool := fun t s =>
    base s || decide (s ∈ (en t).image port)
  have hcnt : ∀ t, t ≤ M → tot n w hn (fun a => tab t (C122.dec n w a)) = fixed.card + t := by
    intro t ht
    rw [tot_tab]
    have hs := hsol (en t)
    have hc : C122.cnt n w hn (tab t) = (fixed ∪ (en t).image code).card := by
      rw [← hs]
      rfl
    have hdisj : Disjoint fixed ((en t).image code) := by
      rw [Finset.disjoint_left]
      intro a ha hb
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hb
      exact (hbf k).2 ha
    rw [hc, Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ hcode,
      card_lt M t ht]
  have heven : fixed.card % 2 = 0 := by
    rcases hfc with h0 | h0
    · rw [h0]
    · rw [h0]
      obtain ⟨k, rfl⟩ : ∃ k, w = k + 1 := ⟨w - 1, by omega⟩
      rw [pow_succ]
      omega
  let raws : Fin (M + 1) → (Fin (n*2^(w+1)) → Bool) := fun t a => tab t.val (C122.dec n w a)
  have hcnt' : ∀ t : Fin (M + 1), tot n w hn (raws t) = fixed.card + t.val :=
    fun t => hcnt t.val (by have := t.isLt; omega)
  have hmono : ∀ (t : Fin M) (a : Fin (n*2^(w+1))),
      raws t.castSucc a = true → raws t.succ a = true := by
    intro t a h
    simp only [raws, tab, Bool.or_eq_true, decide_eq_true_eq] at h ⊢
    rcases h with h | h
    · exact Or.inl h
    · right
      obtain ⟨k, hk, hk2⟩ := Finset.mem_image.mp h
      refine Finset.mem_image.mpr ⟨k, ?_, hk2⟩
      simp only [en, Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_castSucc,
        Fin.val_succ] at hk ⊢
      omega
  let D := (Finset.univ : Finset (Fin M)).filter (fun t => t.val % 2 = 1)
  have hD : ∀ t ∈ D, ∃ j, (C.wires (List.ofFn (raws t.castSucc))).getD j false = true ∧
      (C.wires (List.ofFn (raws t.succ))).getD j false = false := by
    intro t ht
    have hodd : t.val % 2 = 1 := (Finset.mem_filter.mp ht).2
    refine ⟨C.output, ?_, ?_⟩
    · have h1 := hpar (raws t.castSucc)
      rw [hcnt', Nat.testBit_zero, Fin.val_castSucc] at h1
      have h3 : decide ((fixed.card + t.val) % 2 = 1) = true := decide_eq_true (by omega)
      rw [h3] at h1
      exact h1
    · have h1 := hpar (raws t.succ)
      rw [hcnt', Nat.testBit_zero, Fin.val_succ] at h1
      have h3 : decide ((fixed.card + (t.val + 1)) % 2 = 1) = false := decide_eq_false (by omega)
      rw [h3] at h1
      exact h1
  have hcard : M / 2 ≤ D.card := by
    have h := Finset.card_le_card_of_injOn (s := (Finset.univ : Finset (Fin (M/2)))) (t := D)
      (fun k => (⟨2 * k.val + 1, by have := k.isLt; omega⟩ : Fin M))
      (by
        intro k _
        simp only [D, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq]
        omega)
      (by
        intro a _ b _ hab
        simp only [Fin.mk.injEq] at hab
        exact Fin.ext (by omega))
    simpa using h
  have hb := chainBound C hC raws hmono D hD
  omega

theorem C45clean (n w : Nat) (hn : 0 < n) :
    ∃ (gs : List Gate) (outBit : Fin (n+1) → Nat), FanInTwo ⟨gs, 0⟩ ∧
      ReadsBack (n*2^(w+1) + 2*n) ⟨gs, 0⟩ ∧
      gs.length ≤ 16 * (n+1)^2 * 2^(min w (n-1) + (n + min w (n-1) - n)) + 2 ∧
      (∀ b, outBit b < n*2^(w+1) + 2*n + gs.length) ∧
      ∀ (raw : Fin (n*2^(w+1)) → Bool) (b : Fin (n+1)),
        ((Circuit.mk gs 0).wires (List.ofFn (fun a : Fin (n*2^(w+1) + 2*n) =>
          if h : a.val < n*2^(w+1) then raw ⟨a.val, h⟩ else true))).getD (outBit b) false =
          (tot n w hn raw).testBit b.val := by
  obtain ⟨C, outBit, hfan, hrb, hsz, -, hlt, hspec⟩ :=
    PEqualNP.Outside.L_clb_118.aux.C045 n n w hn hn le_rfl
  refine ⟨C.gates, outBit, hfan, hrb, hsz, hlt, ?_⟩
  intro raw b
  have hs := hspec (fun i p => raw (C122.enc n w (i, p))) (fun _ _ => true) b
  show (C.wires _).getD (outBit b) false = _
  convert hs using 3
  · congr 1
    funext a
    split_ifs with h
    · show raw ⟨a.val, h⟩ = raw (C122.enc n w (⟨(a.val / 2^(w+1)) % n, Nat.mod_lt _ hn⟩,
        fun b => (a.val % 2^(w+1)).testBit b.val))
      congr 1
      apply Fin.ext
      show a.val = ((a.val / 2^(w+1)) % n) * 2^(w+1) +
        C122.pval w (fun b => (a.val % 2^(w+1)).testBit b.val)
      have hP : 0 < 2^(w+1) := Nat.pos_of_ne_zero (by positivity)
      have hdiv : a.val / 2^(w+1) < n := (Nat.div_lt_iff_lt_mul hP).mpr h
      rw [Nat.mod_eq_of_lt hdiv]
      have hpv : C122.pval w (fun b => (a.val % 2^(w+1)).testBit b.val) = a.val % 2^(w+1) :=
        C122.ha_bsum_of (w+1) _ (Nat.mod_lt _ hP)
      rw [hpv, Nat.div_add_mod']
    · rfl
  · rw [tot_enc, ← card_xz n _]
    congr 1
    apply Finset.filter_congr
    intro z _
    constructor
    · intro h
      exact ⟨fun _ => rfl, h⟩
    · intro h
      exact h.2

theorem ub_fischer (n w : Nat) (hn : 0 < n) (hw : w + 1 < n) :
    ∃ (C : Circuit) (out : Fin (n+1) → Nat), FanInTwo C ∧ ReadsBack (n*2^(w+1)) C ∧
      C.output = out 0 ∧ (∀ pos, out pos < n*2^(w+1) + C.size) ∧
      (∀ (raw : Fin (n*2^(w+1)) → Bool) (digit : Fin (n+1)),
        (C.wires (List.ofFn raw)).getD (out digit) false = (tot n w hn raw).testBit digit.val) ∧
      notCount C ≤ Nat.clog 2 (n*2^(w+1) + 1) ∧
      ∃ G : Nat, G ≤ 16 * (n+1)^2 * 2^(w + w) + 2 ∧
        C.size ≤ 2 + ((2 * (n*2^(w+1)) * (n*2^(w+1)) + (5 * (n*2^(w+1)) + (n*2^(w+1)) *
          (2 * (n*2^(w+1)) * (n*2^(w+1)) + ((n*2^(w+1)) * 1 + (n*2^(w+1)))))) + 2 * G) := by
  obtain ⟨gs, outBit, hfan45, hrb45, hsz45, hlt45, hspec45⟩ := C45clean n w hn
  obtain ⟨neg, Hneg, hneg⟩ := invG (n*2^(w+1))
  let cF : Sig (n*2^(w+1)) := fun _ => false
  let cT : Sig (n*2^(w+1)) := fun _ => true
  let A0 : Set (Sig (n*2^(w+1))) := Set.range inp
  let A1 := A0 ∪ ({cF} ∪ {cT})
  let A2 := A1 ∪ Set.range neg
  have H1 : BuildN A0 ({cF} ∪ {cT}) 2 0 := constsG
  let v : Fin (n*2^(w+1) + 2*n) → Sig (n*2^(w+1)) := fun a =>
    if h : a.val < n*2^(w+1) then inp ⟨a.val, h⟩ else cT
  have hv : ∀ a, v a ∈ A2 := by
    intro a
    by_cases h : a.val < n*2^(w+1)
    · have e : v a = inp ⟨a.val, h⟩ := dif_pos h
      rw [e]
      exact Or.inl (Or.inl ⟨_, rfl⟩)
    · have e : v a = cT := dif_neg h
      rw [e]
      exact Or.inl (Or.inr (Or.inr rfl))
  have hnv : ∀ a, bnt (v a) ∈ A2 := by
    intro a
    by_cases h : a.val < n*2^(w+1)
    · have e : v a = inp ⟨a.val, h⟩ := dif_pos h
      rw [e]
      have e2 : bnt (inp ⟨a.val, h⟩) = neg ⟨a.val, h⟩ := by
        funext x
        rw [hneg]
        rfl
      rw [e2]
      exact Or.inr ⟨_, rfl⟩
    · have e : v a = cT := dif_neg h
      rw [e]
      exact Or.inl (Or.inr (Or.inl rfl))
  have HDR := dualRail (A := A2) gs v hfan45 hrb45 hv hnv (Or.inl (Or.inr (Or.inr rfl)))
    (Or.inl (Or.inr (Or.inl rfl)))
  have Htot := seq H1 (seq Hneg HDR)
  let dig : Fin (n+1) → Sig (n*2^(w+1)) := fun b => wval gs v (outBit b)
  obtain ⟨gs', out, hfan, hrb, hout, hval, hnc, hlen⟩ := extract Htot dig
    (fun b => Or.inr (Or.inr ⟨outBit b, hlt45 b, Or.inl rfl⟩))
  refine ⟨⟨gs', out 0⟩, out, hfan, hrb, rfl, hout, ?_, ?_, gs.length, ?_, ?_⟩
  · intro raw digit
    show ((Circuit.mk gs' 0).wires (List.ofFn raw)).getD (out digit) false = _
    rw [hval digit raw]
    show ((Circuit.mk gs 0).wires (List.ofFn (fun a => v a raw))).getD (outBit digit) false = _
    have e : (fun a => v a raw) = (fun a : Fin (n*2^(w+1) + 2*n) =>
        if h : a.val < n*2^(w+1) then raw ⟨a.val, h⟩ else true) := by
      funext a
      by_cases h : a.val < n*2^(w+1)
      · have e1 : v a = inp ⟨a.val, h⟩ := dif_pos h
        have e2 : (if h' : a.val < n*2^(w+1) then raw ⟨a.val, h'⟩ else true) = raw ⟨a.val, h⟩ :=
          dif_pos h
        exact (congrFun e1 raw).trans e2.symm
      · have e1 : v a = cT := dif_neg h
        have e2 : (if h' : a.val < n*2^(w+1) then raw ⟨a.val, h'⟩ else true) = true := dif_neg h
        exact (congrFun e1 raw).trans e2.symm
    rw [e]
    exact hspec45 raw digit
  · show notCount ⟨gs', 0⟩ ≤ _
    have := markovNotCount_le_clog (n*2^(w+1))
    omega
  · have hd : min w (n-1) = w := min_eq_left (by omega)
    rw [hd, show n + w - n = w by omega] at hsz45
    exact hsz45
  · show gs'.length ≤ _
    omega

theorem size_zero (n L : Nat) (hn : 0 < n)
    (hL : L ≤ 2 + (n * 1 + (n * 1 + (n + (2 * n * n + (5 * n + ((n + 1) * 1 + (n + 1) * 1))))))) :
    L ≤ 4096 * (n + n * 2^(min n (0+1)) + 1)^4 := by
  obtain ⟨X, hX⟩ : ∃ X, X = n + n * 2^(min n (0+1)) + 1 := ⟨_, rfl⟩
  rw [← hX]
  have hnX : n + 1 ≤ X := by rw [hX]; omega
  have hX1 : 1 ≤ X := by omega
  have h1 : 2 * n * n ≤ 2 * (X * X) := by
    calc 2 * n * n = 2 * (n * n) := by ring
      _ ≤ 2 * (X * X) := Nat.mul_le_mul_left 2 (Nat.mul_le_mul (by omega) (by omega))
  have h4 : X * X ≤ X^4 := by
    have e : X^4 = (X * X) * (X * X) := by ring
    rw [e]
    exact Nat.le_mul_of_pos_right _ (Nat.mul_pos hX1 hX1)
  have h5 : X ≤ X * X := Nat.le_mul_of_pos_left _ hX1
  omega

theorem size_small (n E L : Nat) (hN : 2^n ≤ 2 * E)
    (hL : L ≤ 2 + (2^n * n + (2 * 2^n * 2^n + (5 * (2^n - 1) + (2^n * 1 + (n + 1) * 2^n))))) :
    L ≤ 4096 * (n + E + 1)^4 := by
  obtain ⟨X, hX⟩ : ∃ X, X = n + E + 1 := ⟨_, rfl⟩
  rw [← hX]
  have hNX : 2^n ≤ 2 * X := by omega
  have hnX : n + 1 ≤ X := by omega
  have hX1 : 1 ≤ X := by omega
  have h1 : 2^n * n ≤ 2 * (X * X) := by
    calc 2^n * n ≤ (2 * X) * X := Nat.mul_le_mul hNX (by omega)
      _ = 2 * (X * X) := by ring
  have h2 : 2 * 2^n * 2^n ≤ 8 * (X * X) := by
    calc 2 * 2^n * 2^n ≤ 2 * (2 * X) * (2 * X) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left 2 hNX) hNX
      _ = 8 * (X * X) := by ring
  have h3 : (n + 1) * 2^n ≤ 2 * (X * X) := by
    calc (n + 1) * 2^n ≤ X * (2 * X) := Nat.mul_le_mul hnX hNX
      _ = 2 * (X * X) := by ring
  have h4 : X * X ≤ X^4 := by
    have e : X^4 = (X * X) * (X * X) := by ring
    rw [e]
    exact Nat.le_mul_of_pos_right _ (Nat.mul_pos hX1 hX1)
  have h5 : X ≤ X * X := Nat.le_mul_of_pos_left _ hX1
  omega

theorem size_fischer (n w L G : Nat) (hn : 0 < n)
    (hL : L ≤ 2 + ((2 * (n*2^(w+1)) * (n*2^(w+1)) + (5 * (n*2^(w+1)) + (n*2^(w+1)) *
          (2 * (n*2^(w+1)) * (n*2^(w+1)) + ((n*2^(w+1)) * 1 + (n*2^(w+1)))))) + 2 * G))
    (hG : G ≤ 16 * (n+1)^2 * 2^(w + w) + 2) :
    L ≤ 4096 * (n + n*2^(w+1) + 1)^4 := by
  obtain ⟨I, hI⟩ : ∃ I, I = n * 2^(w+1) := ⟨_, rfl⟩
  rw [← hI] at hL ⊢
  have hw : 2^w ≤ I := by
    rw [hI, pow_succ]
    calc 2^w ≤ 2^w * 2 := by omega
      _ ≤ n * (2^w * 2) := Nat.le_mul_of_pos_left _ hn
  have hww : 2^(w+w) ≤ I * I := by
    rw [pow_add]
    exact Nat.mul_le_mul hw hw
  obtain ⟨X, hX⟩ : ∃ X, X = n + I + 1 := ⟨_, rfl⟩
  rw [← hX]
  have hIX : I ≤ X := by omega
  have hnX : n + 1 ≤ X := by omega
  have hX1 : 1 ≤ X := by omega
  have h2 : I * I ≤ X * X := Nat.mul_le_mul hIX hIX
  have h3 : I * (I * I) ≤ X * (X * X) := Nat.mul_le_mul hIX h2
  have h4 : (n+1)^2 * 2^(w+w) ≤ (X * X) * (X * X) := by
    rw [sq]
    exact Nat.mul_le_mul (Nat.mul_le_mul hnX hnX) (hww.trans h2)
  have h5 : X ≤ X * X := Nat.le_mul_of_pos_left _ hX1
  have h6 : X * X ≤ X * (X * X) := Nat.le_mul_of_pos_left _ hX1
  have h7 : X * (X * X) ≤ (X * X) * (X * X) := by
    calc X * (X * X) ≤ X * X * (X * X) := Nat.mul_le_mul_right _ h5
      _ = (X * X) * (X * X) := rfl
  have h8 : (X * X) * (X * X) = X^4 := by ring
  have e1 : 2 * I * I + (5 * I + I * (2 * I * I + (I * 1 + I))) =
      2 * (I * I) + 5 * I + 2 * (I * (I * I)) + 2 * (I * I) := by ring
  have e2 : 16 * (n+1)^2 * 2^(w+w) = 16 * ((n+1)^2 * 2^(w+w)) := by ring
  rw [e1] at hL
  rw [e2] at hG
  rw [← h8]
  omega

theorem ub (n w : Nat) (hn : 0 < n) :
    ∃ (C : Circuit) (out : Fin (n+1) → Nat), FanInTwo C ∧ ReadsBack (n*2^(w+1)) C ∧
      C.output = out 0 ∧ (∀ pos, out pos < n*2^(w+1) + C.size) ∧
      (∀ (raw : Fin (n*2^(w+1)) → Bool) (digit : Fin (n+1)),
        (C.wires (List.ofFn raw)).getD (out digit) false = (tot n w hn raw).testBit digit.val) ∧
      notCount C ≤ (if w = 0 then Nat.clog 2 (n+1)
        else min n (Nat.clog 2 (n * 2^(min n (w+1)) + 1))) ∧
      C.size ≤ 4096 * (n + n * 2^(min n (w+1)) + 1)^4 := by
  by_cases hw : w = 0
  · subst hw
    obtain ⟨C, out, h1, h2, h3, h4, h5, h6, h7⟩ := ub_zero n hn
    refine ⟨C, out, h1, h2, h3, h4, h5, ?_, size_zero n _ hn h7⟩
    rw [if_pos rfl]
    exact h6
  · by_cases hc : n ≤ Nat.clog 2 (n * 2^(min n (w+1)) + 1)
    · obtain ⟨C, out, h1, h2, h3, h4, h5, h6, h7⟩ := ub_small n w hn
      refine ⟨C, out, h1, h2, h3, h4, h5, ?_, ?_⟩
      · rw [if_neg hw, min_eq_left hc]
        exact h6
      · apply size_small n _ _ _ h7
        have h8 : 2^(n-1) < n * 2^(min n (w+1)) + 1 := Nat.pow_lt_of_lt_clog (by omega)
        have e : 2^n = 2 * 2^(n-1) := by
          rw [← pow_succ']
          congr 1
          omega
        omega
    · have hwn : w + 1 < n := by
        by_contra hle
        have hmin : min n (w+1) = n := min_eq_left (by omega)
        rw [hmin] at hc
        have h9 : 2^n ≤ n * 2^n := Nat.le_mul_of_pos_left _ hn
        have h10 : n < Nat.clog 2 (n * 2^n + 1) :=
          (Nat.lt_clog_iff_pow_lt (by norm_num)).mpr (by omega)
        omega
      have hmin : min n (w+1) = w + 1 := min_eq_right (by omega)
      obtain ⟨C, out, h1, h2, h3, h4, h5, h6, G, hG, h7⟩ := ub_fischer n w hn hwn
      refine ⟨C, out, h1, h2, h3, h4, h5, ?_, ?_⟩
      · rw [hmin] at hc
        rw [if_neg hw, hmin, min_eq_right (by omega)]
        exact h6
      · rw [hmin]
        exact size_fischer n w _ G hn h7 hG

end aux.G

end PEqualNP.Outside.L_clb_118

theorem PEqualNP.Outside.L_clb_118 : (∀ (n w : Nat) (hn : 0 < n),
  let P := 2^(w+1)
  let J := 2^(min n (w+1))
  let E := n*J
  let I := n*P
  let loc := fun k : Nat => (⟨k % n, Nat.mod_lt _ hn⟩ : Fin n)
  let total := fun (raw : Fin I → Bool) =>
    ((Finset.univ : Finset (Fin n → Bool)).filter (fun x => ∀ i : Fin n,
      let pat := ∑ j : Fin (w+1), if x (loc (i.val+j.val)) then 2^j.val else 0
      (List.ofFn raw).getD (i.val*P+pat) false = true)).card
  let U := min n (Nat.clog 2 (E+1))
  let price := if w = 0 then Nat.clog 2 (n+1) else U
  let inv := PEqualNP.NotBracket.notCount
  let basis := PEqualNP.MetaComplexity.FanInTwo
  let parity := fun (C : PEqualNP.CircuitLowerBounds.Circuit) =>
    ∀ raw : Fin I → Bool, C.eval (List.ofFn raw) = (total raw).testBit 0
  let digits := fun (C : PEqualNP.CircuitLowerBounds.Circuit) (out : Fin (n+1) → Nat) =>
    C.output = out 0 ∧ (∀ pos, out pos < I+C.size) ∧ ∀ (raw : Fin I → Bool) (digit : Fin (n+1)),
      (C.wires (List.ofFn raw)).getD (out digit) false = (total raw).testBit digit.val
  (∃ (C : PEqualNP.CircuitLowerBounds.Circuit) (out : Fin (n+1) → Nat),
      basis C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack I C ∧ digits C out ∧
      inv C ≤ price ∧ C.size ≤ 4096*(n+E+1)^4) ∧
    (∀ C, basis C → parity C →
      (0 < w → U ≤ inv C+8) ∧ (n ≤ w+1 → n ≤ inv C) ∧ (w=0 → 1 ≤ inv C)) ∧
    (w=0 → (∃ C, basis C ∧ parity C ∧ inv C = 1) ∧
      ∀ C out, basis C → digits C out → price ≤ inv C)) := by
  intro n w hn P J E I loc total U price inv basis parity digits
  have hlb : ∀ C, basis C → parity C →
      (0 < w → U ≤ inv C+8) ∧ (n ≤ w+1 → n ≤ inv C) ∧ (w=0 → 1 ≤ inv C) := by
    intro C hC hpar
    by_cases hw : w = 0
    · subst hw
      have h1 : 1 ≤ PEqualNP.NotBracket.notCount C :=
        PEqualNP.Outside.L_clb_118.aux.G.lb_zero n hn C hC hpar
      refine ⟨fun h => absurd h (lt_irrefl 0), fun h => ?_, fun _ => h1⟩
      show n ≤ PEqualNP.NotBracket.notCount C
      omega
    · have hw' : 0 < w := Nat.pos_of_ne_zero hw
      obtain ⟨M, hJ, hK, hfull, hM⟩ :=
        PEqualNP.Outside.L_clb_118.aux.G.lb_pos n w hn hw' C hC hpar
      refine ⟨fun _ => PEqualNP.Outside.L_clb_118.aux.G.arith_U n w M _ hw' hJ hK hM,
        fun hle => ?_, fun h => absurd h hw⟩
      have hM2 := hfull hle
      rw [hM2] at hM
      exact PEqualNP.Outside.L_clb_118.aux.G.arith_full n _ hn hM
  refine ⟨?_, hlb, ?_⟩
  · obtain ⟨C, out, h1, h2, h3, h4, h5, h6, h7⟩ := PEqualNP.Outside.L_clb_118.aux.G.ub n w hn
    exact ⟨C, out, h1, h2, ⟨h3, h4, h5⟩, h6, h7⟩
  · intro hw0
    subst hw0
    refine ⟨?_, ?_⟩
    · obtain ⟨C, hC, hpar, hnc⟩ := PEqualNP.Outside.L_clb_118.aux.G.parity_ub_zero n hn
      have h1 := PEqualNP.Outside.L_clb_118.aux.G.lb_zero n hn C hC hpar
      refine ⟨C, hC, hpar, ?_⟩
      show PEqualNP.NotBracket.notCount C = 1
      omega
    · intro C out hC hdig
      obtain ⟨-, -, hval⟩ := hdig
      have h1 := PEqualNP.Outside.L_clb_118.aux.G.digits_lb_zero n hn C out hC hval
      show (if 0 = 0 then Nat.clog 2 (n+1) else U) ≤ PEqualNP.NotBracket.notCount C
      rw [if_pos rfl]
      exact h1
