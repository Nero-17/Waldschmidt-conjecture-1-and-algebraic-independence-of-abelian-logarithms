import JActualTower1506Pullback
import Q484.Curve.StackedJet
namespace Q484.Curve
universe u
theorem tower1512Rows {ι F : Type*} {K L : Type u}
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
    (V : Submodule L E) (c : ℕ → E)
    (R : ∀ j, E →ₗ[L] (Fin (a j) → L))
    (hR : ∀ y ∈ V, ∀ j, R j y ∈ Submodule.span L (Set.range fun i => M j i))
    (s u v : L) (hs : s ≠ 0) (hu : u ≠ 0)
    (h0 : ∀ j p, R j (differentialCoeffs c 0) p =
      s * algebraMap K L (pull j (Pi.single p 1)))
    (h1 : ∀ j p, R j (differentialCoeffs c 1) p =
      u * algebraMap K L (D (pull j (Pi.single p 1))) +
      v * algebraMap K L (pull j (Pi.single p 1))) :
    differentialCoeffs c 0 ∈ V → differentialCoeffs c 1 ∉ V := by
  intro hz hfirst
  have hv (j : ι) : (fun p => algebraMap K L (pull j (Pi.single p 1))) ∈
      Submodule.span L (Set.range fun i => M j i) := by
    have hm := hR _ hz j
    have he : R j (differentialCoeffs c 0) =
        s • (fun p => algebraMap K L (pull j (Pi.single p 1))) := funext (h0 j)
    rw [he] at hm
    simpa only [smul_smul, inv_mul_cancel₀ hs, one_smul] using
      (Submodule.span L (Set.range fun i => M j i)).smul_mem s⁻¹ hm
  have hd (j : ι) : (fun p => algebraMap K L (D (pull j (Pi.single p 1)))) ∈
      Submodule.span L (Set.range fun i => M j i) := by
    let P := Submodule.span L (Set.range fun i => M j i)
    have hm := P.sub_mem (hR _ hfirst j) (P.smul_mem v (hv j))
    have he : R j (differentialCoeffs c 1) -
        v • (fun p => algebraMap K L (pull j (Pi.single p 1))) =
        u • (fun p => algebraMap K L (D (pull j (Pi.single p 1)))) := by
      funext p
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, h1, add_sub_cancel_right]
    rw [he] at hm
    simpa only [smul_smul, inv_mul_cancel₀ hu, one_smul] using P.smul_mem u⁻¹ hm
  exact tower1506PullbackJets r a e M h hk (fun j p => pull j (Pi.single p 1))
    (fun j p => D (pull j (Pi.single p 1))) hv hd D t ht deficient pull inj
    (fun _ _ => rfl) (fun _ _ => rfl)

#print axioms tower1512Rows
end Q484.Curve
