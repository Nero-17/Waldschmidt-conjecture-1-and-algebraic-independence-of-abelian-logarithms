import Q484.HeightFull.MarkedProjectedRow
import Q484.HeightFull.AbscissaLift
import Q484.HeightFull.MarkedPhysicalGeometry
namespace Q484.HeightFull
open NumberField CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddSection Q484.AddGraph
open Q484.Local Q484.AddChange Q484.Projection.ProjectiveChart Q484.Height.MarkedProjection
open scoped CategoryTheory.MonObj Classical
attribute [local instance] sectionAlgebra
set_option maxHeartbeats 3600000
set_option backward.isDefEq.respectTransparency false

variable {L I : Type} [Field L] [NumberField L] [Fintype I] {A : AbelianVariety L}
    (E : VectorExtension A) (e : A.variety.left ⟶ space (Fin 3) L) [IsClosedImmersion e]
    (he : e ≫ projection (Fin 3) L = A.variety.hom)
    (V : E.total.left.Opens) (hV : E.projection.left ⁻¹ᵁ (e ⁻¹ᵁ U L 2) ≤ V)
    (b₀ : Γ(E.total.left,V)) (R : I → E.points)



open Real WeierstrassCurve.Affine
variable {K : I → Type} [∀ i, Fintype (K i)]

include he hV in
theorem markedPhysicalRow (A₀ : Fin 5 → L) (hmodel : VectorAffineModel e A₀)
    (g₂ g₃ : L) (u t : ∀ i, K i → L)
    {Ω : Type} [Field Ω] (W : WeierstrassCurve.Affine Ω)
    (h : Ω → ℝ) (hh : ∀ x, 0 ≤ h x)
    (norm : ∀ (F : Type) [Field F] [NumberField F] (f : F →+* Ω) (x : F),
      h (f x) = affineHeight (fun _ : Unit => x))
    (H : W.Point → ℝ)
    (parallelogram : ∀ x y, H (x+y) + H (x-y) = 2*H x + 2*H y)
    (r : I → W.Point) (marks : ∀ i, K i → W.Point) (h₀ : ℝ)
    (diff : ∀ P, |h (markedX P) - 2 * H P| ≤ h₀) :
    let T := ((Fintype.card I : ℝ) + 2 * Fintype.card (Σ i, K i)) *
        (4 * (∑ i, H (r i)) + 4 * (∑ z : Σ i, K i, H (marks z.1 z.2)) + h₀)
    ∃ A' B : ℝ, 0 ≤ A' ∧ 0 ≤ B ∧
    ∀ (F : Type) [Field F] [NumberField F] [Algebra L F]
    (f : F →+* Ω) (model : (((markedShort g₂ g₃).baseChange F).map f).toAffine = W)
    (N j : ℕ) (hN : 0 < N) (hj : j ≤ N)
    (Q : I → Point ((markedShort g₂ g₃).baseChange F))
    (P : ∀ i, K i → Point ((markedShort g₂ g₃).baseChange F))
    (vec : I → F) (tor : ∀ i, K i → F)
    (ok : Prop) (good : ok → Good Q P)
    (hn : ∀ i k, (2:ℕ) • P i k ≠ 0)
    (hu : ∀ i k, markedX (P i k) = algebraMap L F (u i k))
    (ht : ∀ i k, markedY (P i k) = algebraMap L F (t i k))
    (Y : I → E.ambientPoints F) (projectPoint : E.ambientPoints F →+ W.Point)
    (base : ∀ i, projectPoint (restrictPoints E.total (fieldPointArrow L F) (R i)) = r i)
    (hQ : ok → ∀ i, abscissaLift f model (Q i) = projectPoint (Y i))
    (hP : ∀ i k, abscissaLift f model (P i k) = marks i k)
    (hY : ∀ i, N • Y i = j • restrictPoints E.total (fieldPointArrow L F) (R i))
    (compat : ∀ i x y h, Q i = .some x y h →
      ∃ hy : (E.project _ (Y i)).toMul.left (⊥ : PrimeSpectrum F) ∈ e ⁻¹ᵁ U L 2,
        pivotRatios e 2 (E.project _ (Y i)) hy = ![x,y,1])
    (hB₀ : ok → ∀ i, ∀ hy : (Y i).toMul.left (⊥ : PrimeSpectrum F) ∈ V,
      vec i = ambientEval V (Y i).toMul hy b₀),
    let a := gridPhysical (markedShort g₂ g₃) j N Q P vec tor
    let xp := fun i k => markedX (Q i + P i k)
    let xm := fun i k => markedX (Q i - P i k)
    ∀ (c : FinitePlace F → ℝ) (b : InfinitePlace F → ℝ)
    (C M : ℝ) (hC : 0 ≤ C) (hM : 0 ≤ M)
    (hc : ∀ v, 0 ≤ c v) (hb : ∀ v, 0 ≤ b v)
    (fixed : ∀ s, coefficientCost s c b ≤ C)
    (fin : ok → ∀ (v : FinitePlace F) i j, ∃ l : ℝ, l ≤ lambdaFinite (markedXs a xp xm) v ∧
      log (max 1 (max (v (a.Y i j)) (v ((a.Y i j)⁻¹)))) ≤ c v + M * l)
    (arch : ok → ∀ (v : InfinitePlace F) i j, ∃ l : ℝ, l ≤ lambdaInfinite (markedXs a xp xm) v ∧
      log (max 1 (max ‖v.embedding (a.Y i j)‖ ‖v.embedding ((a.Y i j)⁻¹)‖)) ≤ b v + M * l),
    let D := C + M * ((Fintype.card (I ⊕ (Σ i, K i) ⊕ (Σ i, K i)) : ℝ) / 2 * T)
    jointEnvelope (fun z => ∃ j, ratio (point ok a) j = z)
      (7 * ((1 + B + 4*(A'+T) + D) * (1+log N))) := by
  intro T
  obtain ⟨nonneg,scale,hh₀,compareX⟩ := abscissaComparison W h hh norm H h₀ parallelogram diff
  obtain ⟨A',B,hA',hB,row⟩ := markedProjectedRow E e he V hV b₀ R A₀ hmodel
    (fun _ => g₂) (fun _ => g₃) u t H nonneg scale parallelogram r marks h₀ hh₀
  refine ⟨A',B,hA',hB,?_⟩
  intro F _ _ _ f model N j hN hj Q P vec tor ok good hn hu ht Y projectPoint base hQ hP hY compat hB₀
    a xp xm c b C M hC hM hc hb fixed fin arch
  have geo (ho : ok) := markedPhysicalGeometry g₂ g₃ j N Q P vec tor u t (good ho) hn hu ht
  have charts (ho : ok) := vectorGridX e (markedShort g₂ g₃) j N Q P vec tor
    (fun i => E.project _ (Y i)) (fun i => (good ho i).1) compat
  choose chart hx using charts
  have hw (ho : ok) (i : I) : f (a.W i) = markedX (projectPoint (Y i)) := by
    exact (congrArg f ((geo ho).1 i).symm).trans ((abscissaLift_X f model (Q i)).trans
      (congrArg markedX (hQ ho i)))
  have trio (ho : ok) (i : I) (k : K i) :=
    abscissaLift_three f model (Q i) (P i k) _ _ (hQ ho i) (hP i k)
  exact row F a ok xp xm (fun ho => (geo ho).2) N j hN hj (fun _ => rfl)
    Y projectPoint base Ω f markedX (compareX F f) hw
    (fun ho i k => (trio ho i k).2.1) (fun ho i k => (trio ho i k).2.2)
    hY chart (fun ho i => hB₀ ho i _) (fun ho => (hx ho).1)
    c b C M hC hM hc hb fixed fin arch

#print axioms markedPhysicalRow
end Q484.HeightFull
