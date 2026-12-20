import Q484.JointCrystal.Entry75Action
import Q484.CrystalFull.LiftShortAction
namespace Q484.JointCrystal
open Module Q484.Crystal Q484.CrystalFull
set_option maxHeartbeats 2000000
variable {K F M N : Type} [Field K] [CharZero K] [Field F] [Algebra F K]
    [CharZero F] [DecidableEq F] [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]

private theorem shortRows75 {H : Type} [AddCommGroup H] [Module F H]
    (b : (F × F) ≃ₗ[F] H) (G : Module.End F H) (c : F)
    (A : Matrix (Fin 2) (Fin 2) F)
    (eq : A = traceGauge (-c) * traceTransportRowMatrix
        (b.symm.toLinearMap.comp (G.comp b.toLinearMap)) * traceGauge c) :
    G (b (1,0)) = A 0 0 • b (1,0) + A 0 1 • b (-c,1) ∧
    G (b (-c,1)) = A 1 0 • b (1,0) + A 1 1 • b (-c,1) := by
  let D := b.symm.toLinearMap.comp (G.comp b.toLinearMap)
  have e : A * traceGauge (-c) = traceGauge (-c) * traceTransportRowMatrix D := by
    rw [eq,mul_assoc,trace_gauge_mul_neg,mul_one]
  have h (i j : Fin 2) := congrArg (fun P => P i j) e
  have h0 := traceTransportRowMatrix_apply D (-c,1)
  constructor
  · apply b.symm.injective
    rw [map_add,map_smul,map_smul,b.symm_apply_apply,b.symm_apply_apply]
    change D (1,0) = _
    apply Prod.ext
    · simpa [Matrix.mul_apply,Fin.sum_univ_two,traceGauge,traceTransportRowMatrix] using (h 0 0).symm
    · simpa [Matrix.mul_apply,Fin.sum_univ_two,traceGauge,traceTransportRowMatrix] using (h 0 1).symm
  · apply b.symm.injective
    rw [map_add,map_smul,map_smul,b.symm_apply_apply,b.symm_apply_apply]
    change D (-c,1) = _
    rw [h0]
    apply Prod.ext
    · simpa [Matrix.mul_apply,Fin.sum_univ_two,traceGauge,traceTransportRowMatrix] using (h 1 0).symm
    · simpa [Matrix.mul_apply,Fin.sum_univ_two,traceGauge,traceTransportRowMatrix] using (h 1 1).symm

noncomputable def entry75Reference
    (E : WeierstrassCurve F) [E.IsElliptic] (G : Module.End F (transportH1 E))
    (r : Basis (Fin 2) K M) (s : Basis (Fin 2) K N)
    (e : M ≃ₗ[K] N) (f : M →ₗ[K] M) (v : N →ₗ[K] N)
    (A : Matrix (Fin 2) (Fin 2) F)
    (eq : A = traceGauge (-(E.b₂/12)) * transportCohomMatrix E E G * traceGauge (E.b₂/12))
    (ι : transportH1 E →ₛₗ[algebraMap F K] M)
    (h₀ : r 0 = ι ((traceTransportBasis E.toAffine).equiv (1,0)))
    (h₁ : r 1 = ι ((traceTransportBasis E.toAffine).equiv (-(E.b₂/12),1)))
    (base : ∀ x, f (ι x) = ι (G x)) (comm : ∀ x, v (e x) = e (f x))
    (cup : N →ₗ[K] N →ₗ[K] K) (alt : ∀ x, cup x x = 0)
    (hs : cup (s 0) (s 1) = 1) (hr : cup (e (r 0)) (e (r 1)) = 1) :
    CurveAction r s e f v A.transpose where
  crystal := N
  reference := e
  target := id
  injective := Function.injective_id
  action := v
  compare _ := rfl
  ref_action x := (comm x).symm
  target_action _ := rfl
  columns := by
    obtain ⟨row0,row1⟩ := shortRows75 (traceTransportBasis E.toAffine).equiv G (E.b₂/12) A eq
    intro j
    rw [Fin.sum_univ_two]
    fin_cases j
    · simp only [Fin.zero_eta,Matrix.transpose_apply,h₀,h₁,base,row0,map_add,map_smulₛₗ]
    · simp only [Fin.mk_one,Matrix.transpose_apply,h₀,h₁,base,row1,map_add,map_smulₛₗ]
  cup := cup
  alt := alt
  norm_target := hs
  norm_ref := hr

#print axioms entry75Reference
end Q484.JointCrystal

