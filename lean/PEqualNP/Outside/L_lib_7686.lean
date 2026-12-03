import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_7686

open MvPolynomial

theorem pderiv_bind₁ {R : Type*} [CommRing R] {σ τ : Type*} [Fintype σ] [DecidableEq σ]
    (f : σ → MvPolynomial τ R) (j : τ) (p : MvPolynomial σ R) :
    pderiv j (bind₁ f p) = ∑ i, bind₁ f (pderiv i p) * pderiv j (f i) := by
  induction p using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq =>
    simp only [map_add, hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p i hp =>
    simp only [map_mul, bind₁_X_right, Derivation.leibniz, hp, pderiv_X, smul_eq_mul, map_add, add_mul,
      Finset.sum_add_distrib, Finset.mul_sum]
    congr 1
    · rw [Finset.sum_eq_single i]
      · rw [Pi.single_eq_same, map_one, mul_one]
      · intro b _ hb
        rw [Pi.single_eq_of_ne (Ne.symm hb), map_zero, mul_zero, zero_mul]
      · intro h
        exact absurd (Finset.mem_univ i) h
    · exact Finset.sum_congr rfl fun x _ => by ring

theorem eval_bind₁' {R : Type*} [CommRing R] {σ τ : Type*}
    (a : τ → R) (h : σ → MvPolynomial τ R) (φ : MvPolynomial σ R) :
    eval a (bind₁ h φ) = eval (fun i => eval a (h i)) φ :=
  eval₂Hom_bind₁ _ _ _ _

noncomputable def jac {K : Type} [Field K] {n : ℕ} (F : Fin n → MvPolynomial (Fin n) K) (a : Fin n → K) :
    Matrix (Fin n) (Fin n) K :=
  Matrix.of (fun (k j : Fin n) => eval a (pderiv j (F k)))

theorem jac_bind {K : Type} [Field K] {n : ℕ} (H G : Fin n → MvPolynomial (Fin n) K)
    (a : Fin n → K) :
    jac (fun k => bind₁ G (H k)) a = jac H (fun i => eval a (G i)) * jac G a := by
  ext k j
  simp only [jac, Matrix.of_apply, Matrix.mul_apply, pderiv_bind₁, map_sum, map_mul,
    eval_bind₁']

noncomputable def comp {K : Type} [Field K] {n : ℕ} :
    List (Fin n → MvPolynomial (Fin n) K) → (Fin n → MvPolynomial (Fin n) K) :=
  List.foldr (fun g acc k => MvPolynomial.bind₁ acc (g k)) MvPolynomial.X

theorem comp_append {K : Type} [Field K] {n : ℕ} (l1 l2 : List (Fin n → MvPolynomial (Fin n) K)) :
    comp (l1 ++ l2) = fun k => bind₁ (comp l2) (comp l1 k) := by
  induction l1 with
  | nil =>
    funext k
    show comp l2 k = bind₁ (comp l2) (X k)
    rw [bind₁_X_right]
  | cons g l1 ih =>
    funext k
    show bind₁ (comp (l1 ++ l2)) (g k) = bind₁ (comp l2) (bind₁ (comp l1) (g k))
    rw [ih, bind₁_bind₁]

theorem main {K : Type} [Field K] (n : ℕ)
    (top bot : List (Fin n → MvPolynomial (Fin n) K))
    (mid : Fin n → MvPolynomial (Fin n) K) (a : Fin n → K) :
    (jac (comp (top ++ (mid :: bot))) a).rank ≤
      (jac mid (fun i => eval a (comp bot i))).rank := by
  rw [comp_append]
  have h2 : comp (mid :: bot) = fun k => bind₁ (comp bot) (mid k) := rfl
  rw [jac_bind, h2, jac_bind]
  exact (Matrix.rank_mul_le_right _ _).trans (Matrix.rank_mul_le_left _ _)

end PEqualNP.Outside.L_lib_7686

theorem PEqualNP.Outside.L_lib_7686 : (∀ {K : Type} [Field K] (n : ℕ)
  (top bot : List (Fin n → MvPolynomial (Fin n) K))
  (mid : Fin n → MvPolynomial (Fin n) K)
  (a : Fin n → K),
  let comp : List (Fin n → MvPolynomial (Fin n) K) → (Fin n → MvPolynomial (Fin n) K) :=
    List.foldr (fun g acc k => MvPolynomial.bind₁ acc (g k)) MvPolynomial.X
  let b : Fin n → K := fun i => MvPolynomial.eval a (comp bot i)
  Matrix.rank (Matrix.of (fun (k j : Fin n) =>
    MvPolynomial.eval a (MvPolynomial.pderiv j (comp (top ++ (mid :: bot)) k)))) ≤
  Matrix.rank (Matrix.of (fun (k j : Fin n) =>
    MvPolynomial.eval b (MvPolynomial.pderiv j (mid k))))) := by
  intro K _ n top bot mid a
  exact PEqualNP.Outside.L_lib_7686.main n top bot mid a
