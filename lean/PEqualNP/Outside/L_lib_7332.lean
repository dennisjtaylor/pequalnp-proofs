import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_7332

theorem tele {R : Type} [CommRing R] {ι : Type} [LinearOrder ι] (s : Finset ι) (a b : ι → R) :
    (∏ i ∈ s, a i) - ∏ i ∈ s, b i =
      ∑ i ∈ s, (∏ j ∈ s.filter (fun j => j < i), a j) * (a i - b i) *
        ∏ j ∈ s.filter (fun j => i < j), b j := by
  have h := Finset.prod_sub_ordered s b (fun i => b i - a i)
  simp only [sub_sub_cancel] at h
  have h2 : ∑ i ∈ s, (∏ j ∈ s.filter (fun j => j < i), a j) * (a i - b i) *
        ∏ j ∈ s.filter (fun j => i < j), b j =
      -∑ i ∈ s, (b i - a i) * (∏ j ∈ s.filter (fun j => j < i), a j) *
        ∏ j ∈ s.filter (fun j => i < j), b j := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [h2]
  linear_combination h

theorem edge_sum {R : Type} [CommRing R] (m : ℕ) (w : Fin m → R) :
    Finset.univ.sum (fun e : Fin m =>
      (1 - w e) * (Finset.univ.filter (fun e2 : Fin m => e < e2)).prod (fun e2 => w e2)) =
      1 - Finset.univ.prod (fun e : Fin m => w e) := by
  have h := tele (Finset.univ : Finset (Fin m)) (fun _ => (1 : R)) w
  simp only [Finset.prod_const_one, one_mul] at h
  exact h.symm

theorem prod_bal {R : Type} [CommRing R] (n m q : ℕ) (src tgt : Fin m → Fin n)
    (z : Fin m → R) :
    Finset.univ.prod (fun v : Fin n =>
      (Finset.univ.filter (fun e : Fin m => tgt e = v)).prod (fun e => z e) *
        (Finset.univ.filter (fun e : Fin m => src e = v)).prod (fun e => z e ^ q)) =
      Finset.univ.prod (fun e : Fin m => z e ^ (q + 1)) := by
  rw [Finset.prod_mul_distrib, Finset.prod_fiberwise Finset.univ tgt (fun e => z e),
    Finset.prod_fiberwise Finset.univ src (fun e => z e ^ q), ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun e _ => ?_
  ring

end PEqualNP.Outside.L_lib_7332

theorem PEqualNP.Outside.L_lib_7332 : (∀ {R : Type} [CommRing R] (n m q : ℕ) (src tgt : Fin m → Fin n) (z : Fin m → R) (c : Fin n → R), let bal : Fin n → R := fun v => (Finset.univ.filter (fun e : Fin m => tgt e = v)).prod (fun e => z e) * (Finset.univ.filter (fun e : Fin m => src e = v)).prod (fun e => z e ^ q); 1 - Finset.univ.prod (fun v : Fin n => c v) = Finset.univ.sum (fun e : Fin m => (1 - z e ^ (q + 1)) * (Finset.univ.filter (fun e2 : Fin m => e < e2)).prod (fun e2 => z e2 ^ (q + 1))) + Finset.univ.sum (fun v : Fin n => (Finset.univ.filter (fun u : Fin n => u < v)).prod (fun u => bal u) * (bal v - c v) * (Finset.univ.filter (fun u : Fin n => v < u)).prod (fun u => c u))) := by
  intro R _ n m q src tgt z c bal
  have h1 : Finset.univ.sum (fun e : Fin m => (1 - z e ^ (q + 1)) * (Finset.univ.filter (fun e2 : Fin m => e < e2)).prod (fun e2 => z e2 ^ (q + 1))) =
      1 - Finset.univ.prod (fun e : Fin m => z e ^ (q + 1)) :=
    PEqualNP.Outside.L_lib_7332.edge_sum m (fun e => z e ^ (q + 1))
  have h2 : Finset.univ.sum (fun v : Fin n => (Finset.univ.filter (fun u : Fin n => u < v)).prod (fun u => bal u) * (bal v - c v) * (Finset.univ.filter (fun u : Fin n => v < u)).prod (fun u => c u)) =
      Finset.univ.prod (fun v : Fin n => bal v) - Finset.univ.prod (fun v : Fin n => c v) :=
    (PEqualNP.Outside.L_lib_7332.tele Finset.univ bal c).symm
  have h3 : Finset.univ.prod (fun v : Fin n => bal v) =
      Finset.univ.prod (fun e : Fin m => z e ^ (q + 1)) :=
    PEqualNP.Outside.L_lib_7332.prod_bal n m q src tgt z
  rw [h1, h2, h3]
  ring
