import Q484.HeightFull.ActualVectorAtlasGroup
import Q484.Mixed.DenseExt
import Q484.Geometry.Points

open CategoryTheory MonoidalCategory CartesianMonoidalCategory SemiCartesianMonoidalCategory
open AlgebraicGeometry Q484.Geometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Q484.HeightFull.ActualVectorAtlas
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3600000
variable {K : Type} [Field K] [Algebra K ℂ]
set_option quotPrecheck false
local notation "D₀" => Over (Spec (.of K))
local notation "C₀" => Over.mk (fieldSpecMap K ℂ)

def ComplexTest {T : D₀} (h : (C₀ ⟶ T) → Prop) : Prop :=
  DenseRange (fun x : {p : C₀ ⟶ T // h p} => x.val.left (⊥ : PrimeSpectrum ℂ))

theorem testEq {T X : D₀} [IsReduced T.left] [IsSeparated X.hom] (f g : T ⟶ X)
    (test : ComplexTest (fun p => p ≫ f = p ≫ g)) : f = g :=
  Q484.Mixed.denseExtOver f g (fun p : {p : C₀ ⟶ T // p ≫ f = p ≫ g} => p.val)
    (fun _ => (⊥ : PrimeSpectrum ℂ)) test (fun p => p.property)

theorem installDense {X B : D₀} [GrpObj B] [IsSeparated X.hom]
    [IsReduced X.left] [IsReduced (X ⊗ X).left] [IsReduced ((X ⊗ X) ⊗ X).left]
    (π : X ⟶ B) (e : 𝟙_ D₀ ⟶ X) (m : X ⊗ X ⟶ X) (n : X ⟶ X)
    (base : m ≫ π = (fst X X ≫ π) * (snd X X ≫ π))
    (comm : ComplexTest (fun p : C₀ ⟶ X ⊗ X =>
      plus m (p ≫ fst X X) (p ≫ snd X X) = plus m (p ≫ snd X X) (p ≫ fst X X)))
    (assoc : ComplexTest (fun p : C₀ ⟶ (X ⊗ X) ⊗ X =>
      let x := p ≫ fst (X ⊗ X) X ≫ fst X X
      let y := p ≫ fst (X ⊗ X) X ≫ snd X X
      let z := p ≫ snd (X ⊗ X) X
      plus m (plus m x y) z = plus m x (plus m y z)))
    (unit : ComplexTest (fun p : C₀ ⟶ X => plus m (toUnit C₀ ≫ e) p = p))
    (opp : ComplexTest (fun p : C₀ ⟶ X => plus m p (p ≫ n) = toUnit C₀ ≫ e)) :
    ∃ (_ : GrpObj X) (_ : IsCommMonObj X), IsMonHom π ∧
      (∀ (Y : D₀) (x y : Y ⟶ X), x * y = plus m x y) ∧
      (∀ (Y : D₀) (x : Y ⟶ X), x⁻¹ = x ≫ n) ∧
      (∀ (Y : D₀), (1 : Y ⟶ X) = toUnit Y ≫ e) := by
  have t {Y Z : D₀} (x : Y ⟶ Z) : x ≫ toUnit Z = toUnit Y := Subsingleton.elim _ _
  have tc {Y Z : D₀} (x : Y ⟶ Z) : x ≫ toUnit Z ≫ e = toUnit Y ≫ e := by
    rw [← Category.assoc,t]
  refine installGroup π e m n ?_ ?_ ?_ ?_ ?_
  · intro Y x y
    unfold plus
    rw [Category.assoc,base,MonObj.comp_mul,← Category.assoc,← Category.assoc (lift x y),
      lift_fst,lift_snd]
  · have h : plus m (fst X X) (snd X X) = plus m (snd X X) (fst X X) := by
      apply testEq
      simpa only [plus_pre] using comm
    intro Y x y
    simpa only [plus_pre,lift_fst,lift_snd] using
      congrArg (fun u : X ⊗ X ⟶ X => lift x y ≫ u) h
  · let a := fst (X ⊗ X) X ≫ fst X X
    let b := fst (X ⊗ X) X ≫ snd X X
    let c := snd (X ⊗ X) X
    have h : plus m (plus m a b) c = plus m a (plus m b c) := by
      apply testEq
      simpa only [a,b,c,plus_pre] using assoc
    intro Y x y z
    have h' := congrArg (fun u : (X ⊗ X) ⊗ X ⟶ X => lift (lift x y) z ≫ u) h
    simpa only [a,b,c,plus_pre,← Category.assoc,lift_fst,lift_snd] using h'
  · have h : plus m (toUnit X ≫ e) (𝟙 X) = 𝟙 X := by
      apply testEq
      simpa only [plus_pre,tc,Category.comp_id] using unit
    intro Y f x
    have hf : f = toUnit Y := Subsingleton.elim _ _
    simpa only [plus_pre,tc,Category.comp_id,hf] using
      congrArg (fun u : X ⟶ X => x ≫ u) h
  · apply testEq
    simpa only [plus_pre,tc,Category.comp_id] using opp

#print axioms installDense
end
end Q484.HeightFull.ActualVectorAtlas

