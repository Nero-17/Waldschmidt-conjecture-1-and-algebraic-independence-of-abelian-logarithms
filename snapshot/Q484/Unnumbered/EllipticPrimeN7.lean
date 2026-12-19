import Q484.Unnumbered.EllipticMixedN6
import Q484.QuantFull.MixedIndependence

namespace Q484.Unnumbered
open Q484.Geometry Q484.Mixed MvPolynomial Matrix
open scoped CategoryTheory.MonObj

variable {K : Type} [Field K] [CharZero K]

private theorem prime_power_exclusion {p ℓ : ℕ} (hp : p.Prime) (hl : ℓ.Prime)
    (hne : ℓ ≠ p) (a b : Kˣ) (ha : (a : K) = ℓ) (hb : (b : K) = p)
    (m : ℕ) (k : ℤ) (h : a ^ m = b ^ k) : m = 0 := by
  by_contra hm
  have hd : ℓ ∣ ℓ ^ m := dvd_pow_self _ hm
  cases k with
  | ofNat n =>
    have he : a ^ m = b ^ n := by simpa using h
    have hc := congrArg (fun z : Kˣ => (z : K)) he
    simp only [Units.val_pow_eq_pow_val, ha, hb] at hc
    have hn : ℓ ^ m = p ^ n := by exact_mod_cast hc
    rw [hn] at hd
    exact hne ((Nat.prime_dvd_prime_iff_eq hl hp).mp (hl.dvd_of_dvd_pow hd))
  | negSucc n =>
    have he : a ^ m * b ^ (n+1) = 1 := by
      rw [h, zpow_negSucc, inv_mul_cancel]
    have hc := congrArg (fun z : Kˣ => (z : K)) he
    simp only [Units.val_mul, Units.val_pow_eq_pow_val, Units.val_one, ha, hb] at hc
    have hn : ℓ ^ m * p ^ (n+1) = 1 := by exact_mod_cast hc
    exact hl.not_dvd_one (hn ▸ dvd_mul_of_dvd_left hd (p ^ (n+1)) :
      ℓ ∣ 1)

theorem elliptic_prime_modP {p ℓ : ℕ} (hp : p.Prime) (hl : ℓ.Prime)
    (hne : ℓ ≠ p) (a b : Kˣ) (ha : (a : K) = ℓ) (hb : (b : K) = p) :
    independentModP b (fun _ : Unit => a) := by
  rw [independentModP_iff, bot_sup_eq]
  intro m hm
  obtain ⟨k,hk⟩ := Subgroup.mem_zpowers_iff.mp hm
  have he : a ^ m () = b ^ k := by simpa using hk.symm
  funext u
  cases u
  change m () = 0
  generalize m () = j at he ⊢
  cases j with
  | ofNat n =>
    have hn := prime_power_exclusion hp hl hne a b ha hb n k (by simpa using he)
    simp [hn]
  | negSucc n =>
    have hn := prime_power_exclusion hp hl hne a b ha hb (n+1) (-k) (by
      rw [_root_.zpow_neg, ← he, zpow_negSucc, inv_inv])
    exact (Nat.succ_ne_zero n hn).elim

theorem elliptic_prime_example (main : allPlacesMixedLogarithm)
    [IsAlgClosed K] [Algebra.IsAlgebraic ℚ K]
    {L : Type} [NontriviallyNormedField L] [CharZero L]
    {p : ℕ} [hp : Fact p.Prime] [NormedAlgebra ℚ_[p] L] [CompleteSpace L] [IsAlgClosed L]
    [Algebra K L] (dense : Dense {z : L | IsAlgebraic ℚ_[p] z})
    {A : AbelianVariety K} {E : VectorExtension A} (hu : E.universal)
    {chart : E.parameters (Fin 2)} (hc : E.goodParameters chart)
    {l : E.points →+ (Fin 2 → L)} (hl : E.normalizedLog p chart l)
    {R : E.points} (hd : A.cyclicDense (E.project (fieldSource K) R))
    {f : Kˣ →* Multiplicative L} (hf : NormalizedLog p (algebraMap K L) f)
    (ℓ : ℕ) (hℓ : ℓ.Prime) (hne : ℓ ≠ p) (c : K) :
    let a := Units.mk0 (ℓ : K) (by exact_mod_cast hℓ.ne_zero)
    RingHom.ker (aeval ![l R 0,l R 1,2*l R 0,2*l R 1 + algebraMap K L c,(f a).toAdd] :
      MvPolynomial (Fin 5) K →ₐ[K] L) =
      Ideal.span {X 2 - 2 * X 0, X 3 - 2 * X 1 - C c} := by
  intro a
  let b := Units.mk0 (p : K) (by exact_mod_cast hp.out.ne_zero)
  obtain ⟨g,hg,h⟩ := (main K p L dense A E hu).2 2 chart hc
  have eq := (E.exists_unique_normalizedLog (L := L) p chart hc).unique hg hl
  subst g
  have hi := h R hd Unit b rfl (fun _ => a)
    (elliptic_prime_modP hp.out hℓ hne a b rfl rfl) f hf
  let idx : Fin 3 → Fin 2 ⊕ Unit := ![Sum.inl 0, Sum.inl 1, Sum.inr ()]
  have hinj : Function.Injective idx := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [idx]
  have he : ![l R 0,l R 1,(f a).toAdd] =
      (Sum.elim (l R) (fun _ : Unit => (f a).toAdd)) ∘ idx := by
    funext i
    fin_cases i <;> rfl
  apply elliptic_mixed_example
  rw [he]
  exact hi.comp idx hinj

#print axioms elliptic_prime_example
end Q484.Unnumbered
