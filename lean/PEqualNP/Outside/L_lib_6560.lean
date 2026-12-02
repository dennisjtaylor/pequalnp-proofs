import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_6560

def Tab : Nat := (3753370073 : Nat) + (1514542770 : Nat) * 4294967296

def code (x : Fin 6 → Bool) : Nat := ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0

def dq (q : Nat) : Fin 6 → Bool := fun i => Nat.testBit q (i : Nat)

def PM : List Nat := [80, 136, 40960, 49344, 1114129, 3342336, 10485760, 16843009, 50528256, 84213760, 251658240, 286326784, 1426063360, 2155905152, 3221274624, 3422552064, 68719476752, 146028888064, 206158430208, 549755814016, 687194767360, 4398046511104, 17660905521152, 1125899907104768, 19140298416324608, 144678138062962688, 144680345642467328, 720575940547051520, 1152939096792891392, 4629700416936869888, 5764607524376412160]

def OC : List (Nat × Nat × List Nat) :=
  [(3, 136, [136]),
  (8, 16843009, [16843009]),
  (13, 40960, [40960]),
  (41, 144680345642467328, [144680345642467328]),
  (42, 4398046511104, [4398046511104]),
  (59, 720575940547051520, [720575940547051520]),
  (0, 17891601, [1114129, 16843009]),
  (6, 49360, [80, 49344]),
  (14, 3221274816, [49344, 3221274624]),
  (18, 1125899991056384, [84213760, 1125899907104768]),
  (21, 11730944, [3342336, 10485760]),
  (23, 2158002304, [10485760, 2155905152]),
  (33, 144680483081420800, [146028888064, 144680345642467328]),
  (39, 687194767488, [549755814016, 687194767360]),
  (44, 1152939165512368128, [17660905521152, 1152939096792891392]),
  (49, 144680345676152832, [144678138062962688, 144680345642467328]),
  (50, 19140298416586752, [1125899907104768, 19140298416324608]),
  (54, 4630826316843712512, [19140298416324608, 4629700416936869888]),
  (60, 5764625116562456576, [1152939096792891392, 5764607524376412160]),
  (62, 5782621922885894144, [4629700416936869888, 5764607524376412160]),
  (4, 68720590929, [80, 1114129, 68719476752]),
  (17, 144678138082951168, [3342336, 50528256, 144678138062962688]),
  (20, 288555025, [1114129, 3342336, 286326784]),
  (27, 720575943852163072, [251658240, 3422552064, 720575940547051520]),
  (28, 5764607524461412352, [286326784, 1426063360, 5764607524376412160]),
  (31, 3430989952, [2155905152, 3221274624, 3422552064]),
  (36, 17798344474640, [68719476752, 206158430208, 17660905521152]),
  (37, 764504178688, [146028888064, 206158430208, 687194767360]),
  (57, 721141098113794048, [144678138062962688, 144680345642467328, 720575940547051520]),
  (7, 551911735496, [136, 49344, 2155905152, 549755814016]),
  (15, 3229671616, [40960, 49344, 2155905152, 3221274624]),
  (25, 721138890584555520, [50528256, 251658240, 144678138062962688, 720575940547051520]),
  (26, 3741646848, [84213760, 251658240, 1426063360, 3422552064]),
  (30, 5764607526742048768, [1426063360, 3221274624, 3422552064, 5764607524376412160]),
  (16, 389480721, [1114129, 3342336, 16843009, 50528256, 84213760, 286326784]),
  (24, 1595343105, [16843009, 50528256, 84213760, 251658240, 286326784, 1426063360])]

def LT : List Nat := [6148914691236517205, 12297829382473034410, 18446744073709551615, 3689348814741910323, 14757395258967641292, 18446744073709551615, 1085102592571150095, 17361641481138401520, 18446744073709551615, 71777214294589695, 18374966859414961920, 18446744073709551615, 281470681808895, 18446462603027742720, 18446744073709551615, 4294967295, 18446744069414584320, 18446744073709551615]

def lit (i : Fin 6) (v : Fin 3) : Nat := LT.getD (3 * (i : Nat) + (v : Nat)) 0

def cmv (a0 a1 a2 a3 a4 a5 : Fin 3) : Nat :=
  lit 0 a0 &&& lit 1 a1 &&& lit 2 a2 &&& lit 3 a3 &&& lit 4 a4 &&& lit 5 a5

def cm (c : Fin 6 → Fin 3) : Nat := cmv (c 0) (c 1) (c 2) (c 3) (c 4) (c 5)

def subB (m p : Nat) : Bool := m &&& p == m

def pick (c : Fin 6 → Fin 3) : Nat := (PM.find? (fun p => subB (cm c) p)).getD 0

def gr : List (Nat × Nat × List Nat) → Nat → Nat
  | [], _ => 0
  | e :: t, w => bif Nat.testBit w e.1 then gr t (w ^^^ (w &&& e.2.1)) + 1 else gr t w

def first (u : Nat) : List (Nat × Nat × List Nat) → Option (List Nat)
  | [] => none
  | e :: t => bif Nat.testBit u e.1 then some e.2.2 else first u t

def nc : Nat → Nat → Bool
  | 0, u => decide (0 < gr OC u)
  | b + 1, u => decide (b + 1 < gr OC u) ||
      (match first u OC with
        | none => false
        | some ps => ps.all (fun p => nc b (u ^^^ (u &&& p))))

theorem search : nc 14 Tab = true := by
  decide +kernel

theorem oc_ok : ∀ e ∈ OC, e.1 < 64 ∧ ∀ p ∈ PM, Nat.testBit p e.1 = true → p ∈ e.2.2 ∧ subB p e.2.1 = true := by
  decide +kernel

theorem chk : ∀ a0 a1 a2 a3 a4 a5 : Fin 3, subB (cmv a0 a1 a2 a3 a4 a5) Tab = true →
    PM.any (fun p => subB (cmv a0 a1 a2 a3 a4 a5) p) = true := by
  decide +kernel

theorem lit_x : ∀ x : Fin 6 → Bool, ∀ i : Fin 6, ∀ v : Fin 3,
    (Nat.testBit (lit i v) (code x) = true ↔ (v = (2 : Fin 3) ∨ v = (if x i then 1 else 0))) := by
  decide +kernel

theorem lit_lt : ∀ v : Fin 3, lit 5 v < 2 ^ 64 := by
  decide +kernel

theorem dq_code : ∀ q < 64, code (dq q) = q := by
  decide +kernel

theorem sub_iff (m p : Nat) : subB m p = true ↔ ∀ r, Nat.testBit m r = true → Nat.testBit p r = true := by
  unfold subB
  rw [beq_iff_eq]
  constructor
  · intro h r hr
    have h2 := congrArg (fun z => Nat.testBit z r) h
    simp only [Nat.testBit_and, hr, Bool.true_and] at h2
    exact h2
  · intro h
    apply Nat.eq_of_testBit_eq
    intro r
    rw [Nat.testBit_and]
    cases hr : Nat.testBit m r
    · rfl
    · rw [h r hr]
      rfl

theorem cm_spec (c : Fin 6 → Fin 3) (x : Fin 6 → Bool) :
    Nat.testBit (cm c) (code x) = true ↔ ∀ i : Fin 6, c i = (2 : Fin 3) ∨ c i = (if x i then 1 else 0) := by
  simp only [cm, cmv, Nat.testBit_and, Bool.and_eq_true, lit_x]
  constructor
  · rintro ⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩ i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
    · exact h3
    · exact h4
    · exact h5
  · intro h
    exact ⟨⟨⟨⟨⟨h 0, h 1⟩, h 2⟩, h 3⟩, h 4⟩, h 5⟩

theorem cm_lt (c : Fin 6 → Fin 3) : cm c < 2 ^ 64 :=
  Nat.and_lt_two_pow _ (lit_lt (c 5))

theorem inside (c : Fin 6 → Fin 3)
    (h : ∀ x : Fin 6 → Bool, (∀ i : Fin 6, c i = (2 : Fin 3) ∨ c i = (if x i then 1 else 0)) →
      Nat.testBit Tab (code x) = true) :
    subB (cm c) Tab = true := by
  rw [sub_iff]
  intro q hb
  by_cases hq : q < 64
  · have hx := dq_code q hq
    have hm := (cm_spec c (dq q)).mp (by rw [hx]; exact hb)
    have ht := h (dq q) hm
    rw [hx] at ht
    exact ht
  · have hb' : Nat.testBit (cm c) q = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (cm_lt c) (Nat.pow_le_pow_right (by norm_num) (by omega)))
    rw [hb'] at hb
    exact absurd hb (by decide)

theorem pick_spec (c : Fin 6 → Fin 3) (h : subB (cm c) Tab = true) :
    pick c ∈ PM ∧ subB (cm c) (pick c) = true := by
  have hany := chk (c 0) (c 1) (c 2) (c 3) (c 4) (c 5) h
  rw [List.any_eq_true] at hany
  obtain ⟨p, hp, hpp⟩ := hany
  have hs : (PM.find? (fun p => subB (cm c) p)).isSome := List.find?_isSome.mpr ⟨p, hp, hpp⟩
  obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp hs
  unfold pick
  rw [hr]
  exact ⟨List.mem_of_find?_eq_some hr, List.find?_some hr⟩

theorem zero_iff (p w : Nat) : (p &&& w == 0) = true ↔ ∀ r, Nat.testBit p r = true → Nat.testBit w r = false := by
  rw [beq_iff_eq]
  constructor
  · intro h r hr
    have h2 := congrArg (fun z => Nat.testBit z r) h
    simp only [Nat.testBit_and, hr, Bool.true_and, Nat.zero_testBit] at h2
    exact h2
  · intro h
    apply Nat.eq_of_testBit_eq
    intro r
    rw [Nat.testBit_and, Nat.zero_testBit]
    cases hr : Nat.testBit p r
    · rfl
    · rw [h r hr]
      rfl

theorem gr_le (S : Finset Nat) (hP : ∀ p ∈ S, p ∈ PM) :
    ∀ l : List (Nat × Nat × List Nat), (∀ e ∈ l, e.1 < 64 ∧ ∀ p ∈ PM, Nat.testBit p e.1 = true →
      p ∈ e.2.2 ∧ subB p e.2.1 = true) →
    ∀ w : Nat, (∀ q < 64, Nat.testBit w q = true → ∃ p ∈ S, Nat.testBit p q = true) →
    gr l w ≤ (S.filter (fun p => (p &&& w == 0) = false)).card := by
  intro l
  induction l with
  | nil =>
    intro _ w _
    exact Nat.zero_le _
  | cons e t ih =>
    intro hl w hw
    have he := hl e (List.mem_cons.mpr (Or.inl rfl))
    have ht : ∀ e' ∈ t, e'.1 < 64 ∧ ∀ p ∈ PM, Nat.testBit p e'.1 = true → p ∈ e'.2.2 ∧ subB p e'.2.1 = true :=
      fun e' h' => hl e' (List.mem_cons.mpr (Or.inr h'))
    cases hb : Nat.testBit w e.1
    · rw [gr, hb]
      exact ih ht w hw
    · rw [gr, hb]
      have hw' : ∀ q < 64, Nat.testBit (w ^^^ (w &&& e.2.1)) q = true → ∃ p ∈ S, Nat.testBit p q = true := by
        intro q hq h'
        apply hw q hq
        rw [Nat.testBit_xor, Nat.testBit_and] at h'
        revert h'
        cases Nat.testBit w q <;> simp
      obtain ⟨p0, hp0, hq0⟩ := hw e.1 he.1 hb
      have hnb := (sub_iff p0 e.2.1).mp (he.2 p0 (hP p0 hp0) hq0).2
      have hss : S.filter (fun p => (p &&& (w ^^^ (w &&& e.2.1)) == 0) = false) ⊂
          S.filter (fun p => (p &&& w == 0) = false) := by
        rw [Finset.ssubset_iff_of_subset]
        · refine ⟨p0, Finset.mem_filter.mpr ⟨hp0, ?_⟩, ?_⟩
          · cases hs : (p0 &&& w == 0)
            · rfl
            · have h4 := (zero_iff p0 w).mp hs e.1 hq0
              rw [hb] at h4
              exact absurd h4 (by decide)
          · intro hmem
            have h2 := (Finset.mem_filter.mp hmem).2
            have h3 : (p0 &&& (w ^^^ (w &&& e.2.1)) == 0) = true := by
              rw [zero_iff]
              intro r hr
              rw [Nat.testBit_xor, Nat.testBit_and, hnb r hr]
              cases Nat.testBit w r <;> rfl
            rw [h3] at h2
            exact absurd h2 (by decide)
        · intro p hp
          rw [Finset.mem_filter] at hp ⊢
          refine ⟨hp.1, ?_⟩
          cases hs : (p &&& w == 0)
          · rfl
          · have h3 : (p &&& (w ^^^ (w &&& e.2.1)) == 0) = true := by
              rw [zero_iff]
              intro r hr
              rw [Nat.testBit_xor, Nat.testBit_and, (zero_iff p w).mp hs r hr]
              rfl
            rw [h3] at hp
            exact absurd hp.2 (by decide)
      have h1 := ih ht (w ^^^ (w &&& e.2.1)) hw'
      have h2 := Finset.card_lt_card hss
      show gr t (w ^^^ (w &&& e.2.1)) + 1 ≤ _
      omega

theorem first_spec (u : Nat) (ps : List Nat) : ∀ l : List (Nat × Nat × List Nat), first u l = some ps →
    ∃ e ∈ l, Nat.testBit u e.1 = true ∧ e.2.2 = ps := by
  intro l
  induction l with
  | nil =>
    intro h
    exact absurd h (by simp [first])
  | cons e t ih =>
    intro h
    cases hc : Nat.testBit u e.1
    · rw [first, hc] at h
      obtain ⟨e', he', h1, h2⟩ := ih h
      exact ⟨e', List.mem_cons.mpr (Or.inr he'), h1, h2⟩
    · rw [first, hc] at h
      have h' : some e.2.2 = some ps := h
      exact ⟨e, List.mem_cons.mpr (Or.inl rfl), hc, Option.some.inj h'⟩

theorem nc_sound (b : Nat) : ∀ (u : Nat) (S : Finset Nat), S.card ≤ b → (∀ p ∈ S, p ∈ PM) →
    (∀ q < 64, Nat.testBit u q = true → ∃ p ∈ S, Nat.testBit p q = true) → nc b u = false := by
  induction b with
  | zero =>
    intro u S hS hP hcov
    have h := gr_le S hP OC oc_ok u hcov
    have h2 := Finset.card_filter_le S (fun p => (p &&& u == 0) = false)
    rw [nc]
    exact decide_eq_false (by omega)
  | succ b ih =>
    intro u S hS hP hcov
    have h := gr_le S hP OC oc_ok u hcov
    have h2 := Finset.card_filter_le S (fun p => (p &&& u == 0) = false)
    have h1 : ¬ (b + 1 < gr OC u) := by omega
    rw [nc, decide_eq_false h1, Bool.false_or]
    cases hf : first u OC with
    | none => rfl
    | some ps =>
      obtain ⟨e, he, hq, hps⟩ := first_spec u ps OC hf
      have hok := oc_ok e he
      obtain ⟨p, hp, hbit⟩ := hcov e.1 hok.1 hq
      have hpps : p ∈ ps := by
        rw [← hps]
        exact (hok.2 p (hP p hp) hbit).1
      show ps.all (fun p => nc b (u ^^^ (u &&& p))) = false
      rw [List.all_eq_false]
      refine ⟨p, hpps, ?_⟩
      have hrec := ih (u ^^^ (u &&& p)) (S.erase p) ?_ ?_ ?_
      · rw [hrec]
        decide
      · rw [Finset.card_erase_of_mem hp]
        omega
      · intro r hr
        exact hP r (Finset.mem_of_mem_erase hr)
      · intro r hr hu
        rw [Nat.testBit_xor, Nat.testBit_and] at hu
        have hur : Nat.testBit u r = true := by
          cases h1 : Nat.testBit u r
          · rw [h1] at hu
            simp at hu
          · rfl
        have hpr : Nat.testBit p r = false := by
          cases h2 : Nat.testBit p r
          · rfl
          · rw [hur, h2] at hu
            simp at hu
        obtain ⟨p', hp', hb'⟩ := hcov r hr hur
        refine ⟨p', Finset.mem_erase.mpr ⟨?_, hp'⟩, hb'⟩
        rintro rfl
        rw [hpr] at hb'
        exact Bool.false_ne_true hb'

theorem main (cover : Finset (Fin 6 → Fin 3))
    (hiff : ∀ x : Fin 6 → Bool, (Nat.testBit Tab (code x) = true ↔
      ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0))) :
    14 < cover.card := by
  by_contra hle
  have hle' : cover.card ≤ 14 := Nat.not_lt.mp hle
  have hin : ∀ c ∈ cover, subB (cm c) Tab = true := by
    intro c hc
    apply inside c
    intro x hx
    exact (hiff x).mpr ⟨c, hc, hx⟩
  have hs := nc_sound 14 Tab (cover.image pick) (le_trans Finset.card_image_le hle') ?_ ?_
  · rw [search] at hs
    exact absurd hs (by decide)
  · intro p hp
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hp
    exact (pick_spec c (hin c hc)).1
  · intro q hq hb
    have hx := dq_code q hq
    obtain ⟨c, hc, hm⟩ := (hiff (dq q)).mp (by rw [hx]; exact hb)
    refine ⟨pick c, Finset.mem_image.mpr ⟨c, hc, rfl⟩, ?_⟩
    have h1 := (cm_spec c (dq q)).mpr hm
    rw [hx] at h1
    exact (sub_iff _ _).mp (pick_spec c (hin c hc)).2 q h1

end PEqualNP.Outside.L_lib_6560

theorem PEqualNP.Outside.L_lib_6560 :
¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 14 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((3753370073 : Nat) + (1514542770 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0))) := by
  intro h
  obtain ⟨cover, hcard, hiff⟩ := h
  exact absurd hcard (Nat.not_le.mpr (PEqualNP.Outside.L_lib_6560.main cover hiff))
