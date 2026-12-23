import JMapSevenN7Cross
import Q484.AddBounds.Origin
import Q484.AddBounds.Renorm
import Q484.AddBounds.Cross
import Q484.Main.UniformTranslation
import Q484.Geometry.LocalNorm
import Q484.AddGraph.ChartEval

open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Main Q484.Local
open Q484.Projection.ProjectiveChart Q484.AddGraph
open scoped CategoryTheory.MonObj
namespace Q484.PackSeven
attribute [local instance] sectionAlgebra
set_option maxHeartbeats 9500000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

variable {K I L : Type} [Field K] [Fintype I] [NontriviallyNormedField L] [Algebra K L]
    (A : AbelianVariety K) (e : A.variety.left ⟶ space I K)

def N7FamilyIdentity (o : I → L) (j : I)
    (P : I × I → I × I → I → MvPolynomial (I ⊕ I ⊕ I) L) : Prop :=
  ∀ g : I × I, ∀ t : n7_graph_pairs A e g.1 j g.2 L, ∀ a b : I,
    let v := n7_graph_variables (L := L) A e g.1 j g.2
    let X := fun k => v (.inl k) t
    let Y := fun k => v (.inr (.inl k)) t
    let Z := fun k => v (.inr (.inr k)) t
    X a * Z b - X b * Z a =
      ∑ k, MvPolynomial.eval (Sum.elim X (Sum.elim Y Z)) (P g (a,b) k) * (Y k - o k)

def N7CrossEstimate (o : I → L) (C : ℝ) : Prop :=
  ∀ (P Y : A.pointsOver L) (x y z : I → L),
    Normalized (P.toMul.left ≫ e) x → Normalized (Y.toMul.left ≫ e) y →
    Normalized ((P+Y).toMul.left ≫ e) z → ∀ δ : ℝ, 0 < δ →
    (∀ k, ‖y k - o k‖ ≤ δ) → ∀ a b, ‖x a * z b - x b * z a‖ ≤ C * δ

private theorem n7PivotValues {f : Spec (.of L) ⟶ space I K} {x : I → L}
    (hx : Normalized f x) {i : I} (hi : x i = 1) :
    ∃ h : n7GraphOpen f i, (fun k => n7GraphCoord f i h k) = x := by
  have h := (hx.mem i).mp (by rw [hi]; exact one_ne_zero)
  refine ⟨h,?_⟩
  funext k
  have eq := hx.chart i h k
  rw [hi,one_mul] at eq
  exact eq.symm

private theorem n7ApplyFamily [IsUltrametricDist L]
    (o : I → L) (ho : Normalized ((0 : A.pointsOver L).toMul.left ≫ e) o)
    (j : I) (hj : o j = 1)
    (P : I × I → I × I → I → MvPolynomial (I ⊕ I ⊕ I) L)
    (ident : N7FamilyIdentity A e o j P) :
    ∃ C : ℝ, 1 ≤ C ∧ N7CrossEstimate A e o C := by
  classical
  let family := fun u : (I × I) × (I × I) => P u.1 u.2
  obtain ⟨C,hC,bound⟩ := Q484.AddBounds.weighted_bound family
    (fun t => ‖t‖) (fun _ => norm_nonneg _)
  refine ⟨C,hC,?_⟩
  intro X Y x y z hx hy hz δ hδ near a b
  by_cases small : δ < 1
  · obtain ⟨w,hw,hwj,close⟩ := Q484.AddBounds.renorm_close hy ho small near hj
    obtain ⟨s,hs⟩ := hx.unit
    obtain ⟨r,hr⟩ := hz.unit
    obtain ⟨xs,ex⟩ := n7PivotValues hx hs
    obtain ⟨wj,ew⟩ := n7PivotValues hw hwj
    obtain ⟨zr,ez⟩ := n7PivotValues hz hr
    let t : n7_graph_pairs A e s j r L := ⟨(X,Y),xs,wj,zr⟩
    have eq := ident (s,r) t a b
    let xx := fun k => n7GraphCoord (X.toMul.left ≫ e) s xs k
    let yy := fun k => n7GraphCoord (Y.toMul.left ≫ e) j wj k
    let zz := fun k => n7GraphCoord ((X+Y).toMul.left ≫ e) r zr k
    change xx a * zz b - xx b * zz a =
      ∑ k, MvPolynomial.eval (Sum.elim xx (Sum.elim yy zz)) (P (s,r) (a,b) k) *
        (yy k - o k) at eq
    change xx = x at ex
    change yy = w at ew
    change zz = z at ez
    rw [ex,ew,ez] at eq
    have hv : ∀ i, ‖Sum.elim x (Sum.elim w z) i‖ ≤ 1 := by
      rintro (k | (k | k))
      · exact hx.bound k
      · exact hw.bound k
      · exact hz.bound k
    rw [eq]
    exact bound L (fun _ => rfl) ((s,r),(a,b)) (Sum.elim x (Sum.elim w z)) hv
      (fun k => w k - o k) δ hδ.le close
  · exact (Q484.AddBounds.cross_le_large hx hz (le_of_not_gt small) a b).trans
      (le_mul_of_one_le_left hδ.le hC)

private theorem n7OriginPivot (o : I → L)
    (ho : Normalized ((0 : A.pointsOver L).toMul.left ≫ e) o) (j : I) (hj : o j = 1) :
    let z : Over.mk (fieldSpecMap K K) ⟶ A.variety := 1
    ∃ hz : z.left (⊥ : PrimeSpectrum K) ∈ e ⁻¹ᵁ U K j,
      ∀ i r k : I, o k = algebraMap K L (ambientEval _ z hz (ratios A e ![i,j,r] 1 k)) := by
  intro z
  obtain ⟨h,coords⟩ := Q484.AddBounds.origin_coordinates e o ho j hj
  have self : fieldSpecMap K K = 𝟙 (Spec (.of K)) := by
    change Spec.map (𝟙 (CommRingCat.of K)) = _
    exact Spec.map_id _
  have unit : z = fieldPointArrow K K ≫ A.origin :=
    (MonObj.comp_one (M := A.variety) (fieldPointArrow K K)).symm
  have same : z.left ≫ e = A.origin.left ≫ e := by
    rw [unit]
    change (fieldSpecMap K K ≫ A.origin.left) ≫ e = _
    rw [self,Category.id_comp]
  have hz : z.left (⊥ : PrimeSpectrum K) ∈ e ⁻¹ᵁ U K j := by
    change (z.left ≫ e) (⊥ : PrimeSpectrum K) ∈ U K j
    rw [same]
    exact h
  refine ⟨hz,?_⟩
  intro i r k
  refine (coords k).trans (congrArg (algebraMap K L) ?_)
  have aux (f : Spec (.of K) ⟶ space I K) (eq : f = A.origin.left ≫ e)
      (hh : f (⊥ : PrimeSpectrum K) ∈ U K j) :
      sectionValue (U K j) (sectionEquiv K j (ratio K j k)) f hh =
        sectionValue (U K j) (sectionEquiv K j (ratio K j k)) (A.origin.left ≫ e) h := by
    subst f
    rfl
  exact ((Q484.AddGraph.chartEval (X := A.variety) (L := K) e j z hz k).trans (aux _ same hz)).symm

/-- The polynomials are chosen before the points and the tolerance.
The same coefficient family gives the pointwise identities and the estimate. -/
theorem n7CrossUniformAllCharts [IsClosedImmersion e]
    (he : e ≫ projection I K = A.variety.hom)
    (p : ℕ) [Fact p.Prime] [CharZero L] [NormedAlgebra ℚ_[p] L] [CompleteSpace L]
    [IsAlgClosed L] (o : I → L)
    (ho : Normalized ((0 : A.pointsOver L).toMul.left ≫ e) o) :
    ∃ j : I, o j = 1 ∧
      ∃ (P : I × I → I × I → I → MvPolynomial (I ⊕ I ⊕ I) L) (C : ℝ),
        1 ≤ C ∧ (∀ g u k m, ‖(P g u k).coeff m‖ ≤ C) ∧
        N7FamilyIdentity A e o j P ∧ N7CrossEstimate A e o C := by
  classical
  letI : IsUltrametricDist L := (local_norm p L).1
  obtain ⟨j,hj⟩ := ho.unit
  obtain ⟨hz,origin⟩ := n7OriginPivot A e o ho j hj
  let D := fun g : I × I => Classical.choice (standard_exists A e ![g.1,j,g.2])
  choose P B δ data using fun g : I × I =>
    n7CrossUniform A e he g.1 j g.2 p L (D g) hz (c := 1) zero_lt_one
  have ident : N7FamilyIdentity A e o j P := by
    intro g t a b v X Y Z
    have eq := ((data g).2.2.2.2 t a b).1
    refine eq.trans (Finset.sum_congr rfl ?_)
    intro k _
    rw [origin g.1 g.2 k]
  obtain ⟨C,hC,estimate⟩ := n7ApplyFamily A e o ho j hj P ident
  have pos (g : I × I) : 0 ≤ B g := (data g).1.le
  let C' := C + ∑ g, B g
  have le : C ≤ C' := le_add_of_nonneg_right (Finset.sum_nonneg fun g _ => pos g)
  refine ⟨j,hj,P,C',hC.trans le,?_,ident,?_⟩
  · intro g u k m
    have b : B g ≤ C' :=
      (Finset.single_le_sum (f := B) (fun g _ => pos g) (Finset.mem_univ g)).trans
        (le_add_of_nonneg_left (zero_le_one.trans hC))
    by_cases hm : m ∈ (P g u k).support
    · have hmem : m ∈ n7_common_support (P g) := ((data g).2.2.2.1 u k).1 hm
      exact ((data g).2.2.1 u k ⟨m,hmem⟩).trans b
    · rw [MvPolynomial.notMem_support_iff.mp hm,norm_zero]
      exact (pos g).trans b
  · intro X Y x y z hx hy hZ r hr near a b
    exact (estimate X Y x y z hx hy hZ r hr near a b).trans
      (mul_le_mul_of_nonneg_right le hr.le)

theorem n7TranslationCross [IsClosedImmersion e]
    (he : e ≫ projection I K = A.variety.hom)
    (p : ℕ) [Fact p.Prime] [CharZero L] [NormedAlgebra ℚ_[p] L] [CompleteSpace L]
    [IsAlgClosed L] : Q484.Main.translationCross L e := by
  intro o ho
  obtain ⟨_,_,_,C,hC,_,_,estimate⟩ := n7CrossUniformAllCharts A e he p o ho
  exact ⟨C,hC,estimate⟩

#print axioms n7CrossUniformAllCharts
#print axioms n7TranslationCross
end Q484.PackSeven
