import Q484.HeightFull.MarkedVectorReceive
import Q484.HeightFull.MarkedCurvePoints
import Q484.JointCrystal.ManyNodeSampleReceive
namespace Q484.JointCrystal
open NumberField CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddSection Q484.AddGraph
open Q484.Local Q484.AddChange Q484.Projection.ProjectiveChart Q484.Height.MarkedProjection
open Q484.HeightFull Q484.Division IsDedekindDomain
open scoped CategoryTheory.MonObj Classical
attribute [local instance] sectionAlgebra
set_option maxHeartbeats 3700000
set_option backward.isDefEq.respectTransparency false
variable {K I : Type} [Field K] [NumberField K] [Fintype I] {A : AbelianVariety K}
    (E : VectorExtension A) (e : A.variety.left ⟶ space (Fin 3) K) [IsClosedImmersion e]
    (he : e ≫ projection (Fin 3) K = A.variety.hom)
    (s : ∀ i, standardObject A e i ⟶ E.total)
    (hs : ∀ i, s i ≫ E.projection = standardMap A e i)
    (k : Fin E.degree) (R : I → E.points)

def manyNodeVectorRead (c : K) {F : Type} [Field F] [Algebra K F] {N : ℕ}
    (r : ZMod N) (t : I) (x b : F) : Prop :=
  ∃ Y : E.ambientPoints F, N • Y = r.val • restrictPoints E.total (fieldPointArrow K F) (R t) ∧
    ∃ hy : (E.project _ Y).toMul.left (⊥ : PrimeSpectrum F) ∈ e ⁻¹ᵁ U K 2,
      pivotRatios e 2 (E.project _ Y) hy 0 = x ∧
      b = vectorAt E Y (sectionValueAt E e s 2 (E.project _ Y) hy) k / algebraMap K F c

include he hs in
theorem manyNodeVectorReceive (A₀ : Fin 5 → K) (hcurve : VectorAffineModel e A₀)
    (p : ℕ) [hp : Fact p.Prime] (c : K) (hc : c ≠ 0) :
    ∃ B : ℝ, 0 < B ∧ ∀ (F : Type) [Field F] [NumberField F] [Algebra K F]
    {N : ℕ} [NeZero N] (_ : ¬ p ∣ N) (r : ZMod N) (t : I) (x b : F),
    manyNodeVectorRead E e s k R c r t x b →
    ∀ {Base : Type} [Field Base] [NumberField Base] [Algebra Base F]
    (place : Ideal (𝓞 Base)) [place.IsMaximal] [place.LiesOver (Ideal.span {(p : ℤ)})]
    (v : ↥(primesOverFinset place (𝓞 F))) {Cp : Type} [NormedField Cp]
    (σ : F →+* Cp), (∀ z, ‖σ z‖ = ‖algebraMap F (receiveField F p place v) z‖) →
    ‖σ x‖ ≤ (p:ℝ)^2 → ‖σ b‖ ≤ B := by
  choose C hC loc using fun t => markedVectorReceive E e he s hs k (fun _ : Unit => R t) A₀ hcurve p c hc
  refine ⟨1 + ∑ t, C t, add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun t _ => (hC t).le),?_⟩
  intro F _ _ _ N _ cop r t x b read Base _ _ _ place _ _ v Cp _ σ norm hx
  obtain ⟨Y,hY,hy,eq,hb⟩ := read
  let a : Values (F:=F) (fun _ : Unit => Unit) := ⟨0,fun _ => b,0,0,0,0⟩
  rw [norm]
  refine le_trans ?_ ((Finset.single_le_sum (f:=C) (fun j _ => (hC j).le)
    (Finset.mem_univ t)).trans (le_add_of_nonneg_left zero_le_one))
  refine loc t F a (fun _ => Y) N r.val (NeZero.pos N) r.val_lt.le cop
    (fun _ => hY) (fun _ => hy) (fun _ => hb) place v ?_ ()
  intro _
  rw [eq,← norm]
  exact hx.trans (pow_le_pow_right₀ (by exact_mod_cast hp.out.one_le) (by decide))

#print axioms manyNodeVectorReceive
end Q484.JointCrystal
