import JActualTower1602Multi
namespace Q484.Curve
universe u
theorem tower1610Integral {ι F : Type*} {K L : Type u}
    [Fintype ι] [Field F] [Field K] [Field L]
    [Algebra F K] [Algebra F L] [Algebra K L] [IsScalarTower F K L]
    [IsAlgClosed F] [CharZero K]
    (r a : ι → ℕ)
    (e : ∀ j, (Fin (r j) ⊕ Fin (a j - r j)) ≃ Fin (a j))
    (M : ∀ j, Matrix (Fin (r j)) (Fin (a j)) L)
    (h : AlgebraicIndependent F (fun s : Σ j, Fin (r j) × Fin (a j) =>
      M s.1 s.2.1 s.2.2))
    (hk : Algebra.trdeg F K ≤ 1)
    (D : Derivation F K K) (t : K) (ht : D t = 1)
    (deficient : ∃ i, r i < a i)
    (pull : ∀ i, (Fin (a i) → F) →ₗ[F] K)
    (inj : ∀ i, r i < a i → Function.Injective (pull i))
    {E : Type*} [AddCommGroup E] [Module L E]
    (V : Submodule L E) (c : ℕ → E) (hzero : c 0 ∈ V)
    (R : ∀ j, E →ₗ[L] (Fin (a j) → L))
    (hR : ∀ y ∈ V, ∀ j, R j y ∈ Submodule.span L (Set.range fun i => M j i))
    (φ : K →ₐ[F] PowerSeries L) (f : PowerSeries L)
    (hs : PowerSeries.coeff 0 f ≠ 0) (hw : PowerSeries.coeff 1 (φ t) ≠ 0)
    (hconst : PowerSeries.constantCoeff.comp φ.toRingHom = algebraMap K L)
    (integral : ∀ j p (n : ℕ), R j (c (n + 1)) p =
      PowerSeries.coeff n (f * φ (pull j (Pi.single p 1))) / ((n : L) + 1)) :
    ExactIntegralOrder V c 1 ∨ ExactIntegralOrder V c 2 := by
  letI : CharZero L := charZero_of_injective_algebraMap (algebraMap K L).injective
  refine tower1602Multi r a e M h hk D t ht deficient pull
    (fun _ (l : K →ₗ[F] F) => l) ?_ V c hzero R hR φ f hs hw hconst ?_
  · intro i hi l hl
    obtain ⟨q, hq⟩ := LinearMap.exists_leftInverse_of_injective (pull i)
      (LinearMap.ker_eq_bot.mpr (inj i hi))
    apply LinearMap.ext
    intro x
    let w : K →ₗ[F] F := ∑ p : Fin (a i), x p • ((LinearMap.proj p).comp q)
    have hx : (fun p => w (pull i (Pi.single p 1))) = x := by
      funext p
      have hq' : q (pull i (Pi.single p 1)) = Pi.single p 1 :=
        DFunLike.congr_fun hq (Pi.single p 1)
      simp [w, LinearMap.sum_apply, hq', Pi.single_apply]
    have hz := hl w
    change l (fun p => w (pull i (Pi.single p 1))) = 0 at hz
    rw [hx] at hz
    exact hz
  · intro j p
    ext n
    rw [PowerSeries.coeff_derivative, PowerSeries.coeff_mk, integral]
    have hn : (n : L) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    push_cast
    field_simp

#print axioms tower1610Integral
end Q484.Curve
