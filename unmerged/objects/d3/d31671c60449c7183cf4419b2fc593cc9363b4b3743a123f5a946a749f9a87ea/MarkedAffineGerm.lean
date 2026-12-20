import Q484.HeightFull.VectorChordRegular
import Q484.HeightFull.MarkedChordAffine
namespace Q484.HeightFull
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry Q484.AddChange Q484.AddSection
open Q484.Projection.ProjectiveChart Filter Topology Q484.Height.IntegralTorus
open scoped CategoryTheory.MonObj
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency false

variable {K I : Type} [Field K] [Algebra K ℂ] {A : AbelianVariety K}
    {T : Over (Spec (.of K))} [GrpObj T] [IsCommMonObj T]
    (π : T ⟶ A.variety) [IsMonHom π] (inc : schemeTorus K Unit ⟶ T)
    {t : schemeTorus K Unit ⟶ Over.mk (𝟙 (Spec (.of K)))} (sq : IsPullback inc t π 1)
open Q484.AddGraph Q484.Local Q484.Height
attribute [local instance] sectionAlgebra
local notation "Pt" => schemePoints T (Over.mk (fieldSpecMap K ℂ))

include sq in
theorem markedAffineGerm (X : Fin 3 → Over (Spec (.of K)))
    (hX : ∀ i, IsAffine (X i).left)
    (f : ∀ i, X i ⟶ A.variety) (s : ∀ i, X i ⟶ T) (hs : ∀ i, s i ≫ π = f i)
    (R : Pt → ℂ)
    (read : ∀ c : ℂˣ, R (Additive.ofMul (unitPoint K ℂ Unit (fun _ => Additive.ofMul c) ≫ inc)) = (c : ℂ))
    (b : Fin 3 → ℂ → Pt) (z : ℂ)
    (y : ∀ i, ℂ → (Over.mk (fieldSpecMap K ℂ) ⟶ X i))
    (ha : ∀ i v, AnalyticAt ℂ (fun w => ev (y i w) v) z)
    (localData : ∀ᶠ w in 𝓝 z,
      (y 0 w ≫ f 0) * (y 1 w ≫ f 1) = y 2 w ≫ f 2 ∧
      ∀ i, b i w = Additive.ofMul (y i w ≫ s i)) :
    AnalyticAt ℂ (fun w => R (b 0 w + b 1 w - b 2 w)) z := by
  classical
  let B (i : Fin 3) : Type := Γ((X i).left,⊤)
  letI : ∀ i, Algebra K (B i) := fun i => sectionAlgebra (A := X i) ⊤
  let j (i : Fin 3) : factor (K := K) B i ⟶ X i :=
    Over.homMk (isAffineOpen_top (X i).left).fromSpec
      (sectionAlgebra_fromSpec (A := X i) ⊤ (isAffineOpen_top _))
  have hj (i) (p : Over.mk (fieldSpecMap K ℂ) ⟶ X i) : chartPull (ev p) ≫ j i = p := by
    apply Over.OverMorphism.ext
    have he : ev p = ambientEval ⊤ p (by trivial) := by
      ext a
      rw [ev_apply,ambientEval_apply]
      unfold sectionValue
      erw [Scheme.Hom.appLE_eq_app p.left (U := ⊤)]
      rfl
    rw [he]
    exact ambientEval_fromSpec ⊤ p (by trivial) (isAffineOpen_top _)
  let coord (i : Fin 3) (v : ∀ k, B k) := v i
  have sur (i) : Function.Surjective (MvPolynomial.aeval (R := K) (coord i)) := by
    intro a
    refine ⟨MvPolynomial.X (Function.update (fun k => (0 : B k)) i a),?_⟩
    rw [MvPolynomial.aeval_X]
    exact Function.update_self ..
  obtain ⟨P,hP⟩ := markedChordAffine π inc sq (B := B) (fun i => j i ≫ f i)
    (fun i => j i ≫ s i) (fun i => by rw [Category.assoc,hs]) coord sur
  let g := fun w (v : Fin 3 × (∀ i, B i)) => ev (y v.1 w) (v.2 v.1)
  apply (vectorChordAnalytic P g z (fun v => ha v.1 (v.2 v.1))).congr
  filter_upwards [localData] with w hw
  obtain ⟨add,bv⟩ := hw
  obtain ⟨c,eq,val⟩ := hP ℂ (fun i => ev (y i w)) (by
    simp only [← Category.assoc,hj]
    exact add)
  simp only [← Category.assoc,hj] at eq
  simp only [bv,eq,read]
  exact val.symm

#print axioms markedAffineGerm
end Q484.HeightFull
