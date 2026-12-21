import JExampleExplicit
import Q484.Rank.NonTorsionLog
import Q484.Rank.ExtensionDimension
namespace Q484.Unnumbered
open Q484.Local Q484.Spread Q484.Geometry Q484.Rank CategoryTheory AlgebraicGeometry Matrix
open scoped CategoryTheory.MonObj
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
theorem example_axis_nonzero {K L : Type} [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K]
    [NontriviallyNormedField L] [CharZero L] [CompleteSpace L] [Algebra K L]
    {p : ℕ} [Fact p.Prime] [NormedAlgebra ℚ_[p] L]
    {A : AbelianVariety K} {E : VectorExtension A}
    (dim : Module.finrank K (lieSpace A.variety A.origin) = 1)
    {chart : E.parameters (Fin 2)} (hc : E.goodParameters chart)
    {l : E.points →+ (Fin 2 → L)} (hl : E.normalizedLog p chart l)
    (c : (E.project (fieldSource K)).ker →+ K)
    (axis : ∀ Y : (E.project (fieldSource K)).ker, l Y.val = ![0,algebraMap K L (c Y)]) :
    ∃ Y, c Y ≠ 0 := by
  have hd := extension_parameter_dimension E chart hc
  rw [dim] at hd
  let j : Fin E.degree := ⟨0,by omega⟩
  let φ := Scheme.ΓSpecIso (.of K)
  let v : Fin E.degree → Γ((fieldSource K).left, ⊤) := fun _ => φ.inv (1 : K)
  let Y : (E.project (fieldSource K)).ker :=
    ⟨E.kernel (fieldSource K) v, (E.exactness (fieldSource K) _).mpr ⟨v,rfl⟩⟩
  refine ⟨Y,?_⟩
  intro hz
  have h0 : l Y.val = 0 := by
    rw [axis Y,hz,map_zero]
    funext i
    fin_cases i <;> rfl
  obtain ⟨m,hm,he⟩ := (extensionLog_zero_iff_torsion E p chart hc l hl Y.val).mp h0
  have hv : m • v = 0 := by
    apply E.faithful (fieldSource K)
    rw [map_nsmul,map_zero]
    exact he
  have hj : m • φ.inv (1 : K) = 0 := congrFun hv j
  have hi := congrArg φ.hom hj
  have hunit : φ.hom (φ.inv (1 : K)) = (1 : K) := ConcreteCategory.congr_hom φ.inv_hom_id (1 : K)
  rw [map_nsmul,map_zero,hunit] at hi
  change m • (1 : K) = 0 at hi
  simpa [nsmul_eq_mul,hm.ne'] using hi
end Q484.Unnumbered

