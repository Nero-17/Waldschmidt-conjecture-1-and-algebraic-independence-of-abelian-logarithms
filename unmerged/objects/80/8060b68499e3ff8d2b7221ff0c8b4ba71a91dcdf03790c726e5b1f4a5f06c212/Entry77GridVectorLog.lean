import Q484.HeightFull.MarkedOrbitVectorFinite
namespace Q484.JointCrystal
open Q484.HeightFull
open NumberField CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddSection Q484.AddGraph
open Q484.Local Q484.AddChange Q484.Projection.ProjectiveChart Q484.Height.MarkedProjection
open scoped CategoryTheory.MonObj Classical
attribute [local instance] sectionAlgebra
set_option maxHeartbeats 3600000
set_option backward.isDefEq.respectTransparency false

variable {L : Type} [Field L] [NumberField L] {A : AbelianVariety L}
    (E : VectorExtension A) (e : A.variety.left ⟶ space (Fin 3) L) [IsClosedImmersion e]
    (he : e ≫ projection (Fin 3) L = A.variety.hom)
    (s : ∀ i, standardObject A e i ⟶ E.total)
    (hs : ∀ i, s i ≫ E.projection = standardMap A e i) (k : Fin E.degree) (R : E.points)

open Real WeierstrassCurve.Affine
open Q484.Crystal Q484.Height
open Q484.Height.MarkedProjection
include he hs in
theorem entry77GridVectorLog (c : L) (A₀ : Fin 5 → L)
    (hmodel : VectorAffineModel e A₀) :
    ∃ (A P T : ℕ) (c₀ : ℝ), 0 < A ∧ 0 < P ∧ 0 < T ∧ 0 ≤ c₀ ∧ ∀ (F : Type) [Field F] [NumberField F] [Algebra L F]
    (m N : ℕ), 0 < m → 0 < N →
      ∀ (v : FinitePlace F) (Y : E.ambientPoints F) (j : ℕ), j ≤ N →
      N • Y = j • restrictPoints E.total (fieldPointArrow L F) R →
      ∀ hy : (E.project _ Y).toMul.left (⊥ : PrimeSpectrum F) ∈ e ⁻¹ᵁ U L 2,
      v (pivotRatios e 2 (E.project _ Y) hy 0) ≤ exp (2*log ((v ((m*N:ℕ):F))⁻¹)) →
      v (vectorAt E Y (sectionValueAt E e s 2 (E.project _ Y) hy) k / algebraMap L F c) ≤
        (let L := fun n : ℕ => log ((v (n:F))⁻¹)
         exp (L A + c₀ * (3*(2*L (m*N)) + 2*L P + (L A + L N)) + L T)) := by
  obtain ⟨M,u,_,P,_,_,hM,hu,_,hP,_,_,loc⟩ :=
    markedVectorSection E e he s hs k (fun _ : Unit => R) A₀ hmodel (D:=0) le_rfl
  obtain ⟨T,_,hT,_,den⟩ := vectorCoefficientsUniform (fun _ => c⁻¹)
  refine ⟨M (),P,T,u (),hM (),hP,hT,hu (),?_⟩
  intro F _ _ _ m N hm hn
  intro v Y j hj hdiv hy hx
  let a : Values (F:=F) (fun _ : Unit => Unit) :=
    ⟨0,fun _ => vectorAt E Y (sectionValueAt E e s 2 (E.project _ Y) hy) k,0,0,0,0⟩
  have h := ((loc F a (fun _ => Y) N j hn hj (fun _ => hdiv) (fun _ => hy)
    (fun _ => rfl)).2.2 v (2*log ((v ((m*N : ℕ):F))⁻¹))
    (mul_nonneg (by norm_num) (integerLog_nonneg (m*N) v)) (fun _ => hx)).1
  rw [div_eq_mul_inv,← map_inv₀,map_mul]
  dsimp only
  rw [exp_add]
  exact mul_le_mul (h ()) ((den F).2.2.2.1 v 0) (NonnegHomClass.apply_nonneg v _) (exp_pos _).le
#print axioms entry77GridVectorLog
end Q484.JointCrystal
