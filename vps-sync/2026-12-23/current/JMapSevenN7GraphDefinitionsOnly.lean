import JPackSevenChartRing
import JPackSevenGraphGeneration
import JPackSevenChartUnit
open Q484.Main CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Projection.ProjectiveChart
open scoped CategoryTheory.MonObj
namespace Q484.PackSeven
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
variable {K L I : Type} [Field K] [Field L] [Algebra K L] [Fintype I]
    (A : AbelianVariety K) (f : A.variety.left ⟶ space I K) (i j r : I)

def n7GraphOpen (y : Spec (.of L) ⟶ space I K) (u : I) : Prop :=
  y (⊥ : PrimeSpectrum L) ∈ U K u

def n7GraphCoord (y : Spec (.of L) ⟶ space I K) (u : I)
    (h : n7GraphOpen y u) (v : I) : L :=
  sectionValue (U K u) (sectionEquiv K u (ratio K u v)) y h

abbrev n7_graph_pairs (L : Type) [Field L] [Algebra K L] :=
  {P : A.pointsOver L × A.pointsOver L //
    n7GraphOpen (L := L) (P.1.toMul.left ≫ f) i ∧ n7GraphOpen (L := L) (P.2.toMul.left ≫ f) j ∧
    n7GraphOpen (L := L) ((P.1 + P.2).toMul.left ≫ f) r}

def n7_graph_variables (t : I ⊕ (I ⊕ I)) (P : n7_graph_pairs A f i j r L) : L :=
  match t with
  | .inl k => n7GraphCoord (L := L) (P.val.1.toMul.left ≫ f) i P.property.1 k
  | .inr (.inl k) => n7GraphCoord (L := L) (P.val.2.toMul.left ≫ f) j P.property.2.1 k
  | .inr (.inr k) => n7GraphCoord (L := L) ((P.val.1 + P.val.2).toMul.left ≫ f) r P.property.2.2 k
end
end Q484.PackSeven
