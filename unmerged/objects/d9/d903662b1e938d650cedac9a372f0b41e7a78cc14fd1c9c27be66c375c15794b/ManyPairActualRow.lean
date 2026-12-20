import Q484.JointCrystal.ManyPairRowUnion
import Q484.JointCrystal.ManyPairVectorFamily
import Q484.SingleCrystal.ChainVectorSection
namespace Q484.JointCrystal
open NumberField CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddSection Q484.AddGraph
open Q484.Local Q484.AddChange Q484.Projection.ProjectiveChart Q484.Height.MarkedProjection
open Q484.HeightFull Q484.Division Q484.Height Q484.Crystal WeierstrassCurve.Affine
open scoped CategoryTheory.MonObj Classical
attribute [local instance] sectionAlgebra
set_option maxHeartbeats 5000000
set_option maxRecDepth 13000
set_option backward.isDefEq.respectTransparency false
open ManyNodeVectorModel
variable {K S Ω : Type} [Field K] [NumberField K] [Fintype S] [Field Ω]
theorem manyPairActualRow (M : Option S → ManyNodeVectorModel K) (g₂ g₃ : Option S → K)
    (W : Option S → WeierstrassCurve.Affine Ω)
    (h : Ω → ℝ) (hh : ∀ x, 0 ≤ h x)
    (norm : ∀ (F : Type) [Field F] [NumberField F] (f : F →+* Ω) (x : F),
      h (f x) = affineHeight (fun _ : Unit => x))
    (H : ∀ i, (W i).Point → ℝ)
    (par : ∀ i x y, H i (x+y) + H i (x-y) = 2*H i x + 2*H i y)
    (h₀ : Option S → ℝ) (diff : ∀ i P, |h (markedX P) - 2 * H i P| ≤ h₀ i) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (F : Type) [Field F] [NumberField F] [Algebra K F] [DecidableEq F]
    (f : F →+* Ω) (model : ∀ i, (((markedShort (g₂ i) (g₃ i)).baseChange F).map f).toAffine = W i)
    {G : Type} {N : ℕ} [NeZero N]
    (β : ∀ i, killedBy N ((M i).A.pointsOver F) ≃+ ZMod N × ZMod N)
    (φ : ∀ i, (M i).A.pointsOver F →+ Point ((markedShort (g₂ i) (g₃ i)).baseChange F))
    (inj : ∀ i, Function.Injective (φ i))
    (q : ∀ i, killedBy N ((markedShort (g₂ i) (g₃ i)).baseChange F).Point → killedBy N ((M i).A.pointsOver F))
    (hq : ∀ i p, φ i (q i p).val = p.val)
    (P : G → ManyNodePoints (fun i => markedShort (g₂ i) (g₃ i)) F N)
    (compat : ∀ i z x y h, φ i z = .some x y h →
      ∃ hy : z.toMul.left (⊥ : PrimeSpectrum F) ∈ (M i).e ⁻¹ᵁ U K 2, pivotRatios (M i).e 2 z hy = ![x,y,1]),
    let B := manyPairVectorFamily M (fun i => markedShort (g₂ i) (g₃ i)) β q P
    ∀ y, jointEnvelope (fun z => ∃ j, ratio (point (manyPairValid P y) (manyPairValues P B y)) j = z)
      (C*(1+Real.log N)) := by
  choose C hc row using fun i => manyNodeSectionPure (I:=Fin 2) (M i).E (M i).e (M i).he (M i).s
    (M i).hs (M i).k (M i).c (M i).coeff (M i).model (g₂ i) (g₃ i) (W i) h hh norm
    (H i) (par i) (h₀ i) (diff i)
  have hsum : 0 ≤ ∑ i, C i := Finset.sum_nonneg fun i _ => hc i
  refine ⟨Fintype.card (Option S) * ∑ i, C i,by positivity,?_⟩
  intro F _ _ _ dec
  have deq : dec = (fun a b => Classical.propDecidable (a = b)) := Subsingleton.elim _ _
  subst dec
  intro f model G N _ β φ inj q hq P compat B y
  rw [mul_assoc]
  apply manyPairRowUnion P B y
  intro i
  have good : manyPairValid P y → ∀ j, (q i (P y i j)).val ≠ 0 := by
    intro hy j hj
    apply hy i j
    rw [← hq i, hj, map_zero]
  have e := row i F f (model i) N 0 (NeZero.pos N) (Nat.zero_le N)
    (fun j => (q i (P y i j)).val) (φ i) (inj i) (fun j => B y (i,j)) (manyPairValid P y)
    good (fun j => (q i (P y i j)).property) (compat i) (by
      intro _ j Y pr kill hy
      change (M i).value ((M i).pure (β i) (q i (P y i j)).val) = _
      rw [(M i).pure_eq (β i) _ Y pr kill]
      exact (M i).value_eq _ hy)
  simp only [hq] at e
  exact e.mono (fun _ h => h) (mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (f:=C) (fun j _ => hc j) (Finset.mem_univ i))
    (add_nonneg zero_le_one (Real.log_nonneg (by exact_mod_cast (show 1 ≤ N from NeZero.pos N)))))
#print axioms manyPairActualRow
end Q484.JointCrystal

