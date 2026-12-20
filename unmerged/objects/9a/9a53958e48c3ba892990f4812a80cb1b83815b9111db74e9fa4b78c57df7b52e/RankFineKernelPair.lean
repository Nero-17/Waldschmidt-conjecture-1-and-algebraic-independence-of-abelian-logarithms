import Q484.HeightFull.RankRegulatorStatement
import Q484.HeightFull.RankFineKernel

namespace Q484.Height
open scoped TensorProduct

theorem rankFineKernelPair {I G K L F : Type} [Fintype I] [LinearOrder I] [AddCommGroup G]
    [Field K] [Field L] [Field F] [CharZero F] [Algebra K L] [Algebra F L]
    (P : I → G) (q : G →+ F) (b h : G → F) (hh : BernardiNormalized b h)
    (reg : RankRegulatorStatement K L P q h) :
    ∃ (e : Module.Basis I F (F ⊗[ℤ] G)) (B : LinearMap.BilinForm F (F ⊗[ℤ] G))
      (f : (F ⊗[ℤ] G) →ₗ[F] F),
      (∀ i, e i = (1 : F) ⊗ₜ[ℤ] P i) ∧
      (∀ x y, B ((1 : F) ⊗ₜ[ℤ] x) ((1 : F) ⊗ₜ[ℤ] y) = heightPolar h x y) ∧
      (∀ x, f ((1 : F) ⊗ₜ[ℤ] x) = q x) ∧ B.Nondegenerate ∧
      (B.restrict (LinearMap.ker f)).Nondegenerate := by
  obtain ⟨e, B, f, he, hb, hf, _, _, ht, hd⟩ := reg
  have hn : B.Nondegenerate := by
    by_contra hB
    have hz := (hd 0).mp (by simpa only [zero_smul, add_zero] using hB)
    apply ht
    rw [← hz, map_zero]
    exact (show IsIntegral K (0 : L) from isIntegral_zero).isAlgebraic
  refine ⟨e,B,f,he,hb,hf,hn,kernel_of_exception B f ?_ hn _ ((hd _).mpr rfl)⟩
  have eq : B = B.flip := by
    apply e.ext
    intro i
    apply e.ext
    intro j
    change B (e i) (e j) = B (e j) (e i)
    rw [he, he, hb, hb, hh.polar.1]
  exact fun x y => DFunLike.congr_fun (DFunLike.congr_fun eq x) y

theorem rankFineKernelLow {I V F : Type*} [Subsingleton I] [Field F]
    [AddCommGroup V] [Module F V] (e : Module.Basis I F V) (f : V →ₗ[F] F)
    (hn : ∀ i, f (e i) ≠ 0) : ∀ x, f x = 0 → x = 0 := by
  intro x hx
  apply e.repr.injective
  ext i
  have h : x = e.repr x i • e i := by
    apply e.repr.injective
    ext j
    rw [Subsingleton.elim j i]
    simp
  rw [h, map_smul, smul_eq_mul] at hx
  simpa using (mul_eq_zero.mp hx).resolve_right (hn i)

theorem rankFineKernelTrivial {p : ℕ} [Fact p.Prime] {M V Y : Type*}
    [AddCommGroup M] [Module ℤ_[p] M] [AddCommGroup Y] [Module ℤ_[p] Y]
    [AddCommGroup V] [Module ℚ_[p] V] [Module ℤ_[p] V]
    (j : M →ₗ[ℤ_[p]] V) (φ : M →ₗ[ℤ_[p]] Y)
    (log : Y →ₗ[ℤ_[p]] ℚ_[p]) (f : V →ₗ[ℚ_[p]] ℚ_[p])
    (comm : ∀ x, f (j x) = log (φ x))
    (inject : ∀ x, φ x = 0 → j x = 0 → x = 0)
    (hf : ∀ x, f x = 0 → x = 0) :
    LinearMap.ker φ = ⊥ ∧ ∀ (B : LinearMap.BilinForm ℚ_[p] V)
      (e : Empty → LinearMap.ker φ), (Matrix.of fun i k => B (j (e i).val) (j (e k).val)).det = 1 := by
  constructor
  · exact eq_bot_iff.mpr (fun x hx => inject x hx (hf _ (by rw [comm, LinearMap.mem_ker.mp hx, map_zero])))
  · intro B e
    simp

#print axioms rankFineKernelPair
#print axioms rankFineKernelLow
#print axioms rankFineKernelTrivial
end Q484.Height

