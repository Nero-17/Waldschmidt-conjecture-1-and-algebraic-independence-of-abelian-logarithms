import Q484.Rank.D11Milne
import Q484.Main.RationalRanks
namespace Q484.Rank
open Q484.Geometry CategoryTheory CategoryTheory.Limits
open scoped Classical CategoryTheory.MonObj
noncomputable section
set_option maxHeartbeats 2000000
local notation "Ω" => AlgebraicClosure ℚ

/-- The factor inclusion j and projection q for the addition isogeny a.
Only the identity on the first factor and the left inverse relation
from Milne AV §§8,12 are used. -/
def d11AdditionData (P : AbelianVariety ℚ) : Prop :=
  letI := baseTopology P Ω
  ∀ H : AddSubgroup (P.pointsOver Ω), IsClosed (H : Set (P.pointsOver Ω)) →
    IsConnected (H : Set (P.pointsOver Ω)) →
    (∀ σ : Ω ≃ₐ[ℚ] Ω, ∀ y ∈ H, σ • y ∈ H) → H ≠ ⊤ →
    ∃ (B W : AbelianVariety ℚ) (j : B.variety ⟶ W.variety)
      (q : W.variety ⟶ B.variety) (a : W.variety ⟶ P.variety)
      (u : P.variety ⟶ W.variety) (_hj : IsMonHom j) (_hq : IsMonHom q)
      (_ha : IsMonHom a) (_hu : IsMonHom u) (n : ℕ), 0 < n ∧
      Set.range (mapFieldPoints (L := Ω) (j ≫ a)) = (H : Set (P.pointsOver Ω)) ∧
      j ≫ q = 𝟙 _ ∧ a ≫ u = W.multiplication n

theorem d11_of_addition (P : AbelianVariety ℚ) (data : d11AdditionData P) :
    d11MilneData P := by
  letI := baseTopology P Ω
  intro H hc hk hg hp
  obtain ⟨B,W,j,q,a,u,hj,hq,ha,hu,n,hn,him,hjq,hau⟩ := data H hc hk hg hp
  refine ⟨B,j ≫ a,u ≫ q,inferInstance,inferInstance,n,hn,him,?_⟩
  intro x
  let y := mapFieldPoints (L := Ω) j x
  have hy : mapFieldPoints (L := Ω) q y = x := by
    apply Additive.toMul.injective
    change (x.toMul ≫ j) ≫ q = x.toMul
    rw [Category.assoc,hjq,Category.comp_id]
  have h : mapFieldPoints (L := Ω) u (mapFieldPoints (L := Ω) (j ≫ a) x) = n • y := by
    apply Additive.toMul.injective
    change (x.toMul ≫ j ≫ a) ≫ u = (n • y).toMul
    rw [← Category.assoc,Category.assoc _ a u,hau]
    change y.toMul ≫ W.multiplication n = _
    rw [W.multiplication_apply,natCast_zsmul]
  calc
    _ = mapFieldPoints (L := Ω) q
        (mapFieldPoints (L := Ω) u (mapFieldPoints (L := Ω) (j ≫ a) x)) :=
      congrArg Additive.ofMul (Category.assoc _ u q).symm
    _ = n • x := by rw [h,map_nsmul,hy]
end
end Q484.Rank

namespace Q484.Main
open Q484.Rank Q484.Geometry Q484.Spectral Q484.Tensor Q484.OneEquation
open CategoryTheory CategoryTheory.Limits
open scoped Classical CategoryTheory.MonObj
local notation "Ω" => AlgebraicClosure ℚ
theorem d11_corollary (refs : ClassicalReferences) (flux : fixedTerminalFlux ordinaryTargets)
    (seed : ∃ cost, (probeEuclideanTarget cost).ordinary)
    (A : AbelianVariety ℚ) (simple : simpleOnGeometricSubgroups A Ω)
    [Module.Finite ℤ A.points]
    (milne : ∀ (P : AbelianVariety ℚ) (π : powerIndex A Ω → (P.variety ⟶ A.variety)),
      (∀ i, IsMonHom (π i)) →
      IsLimit (Fan.mk (f := fun _ : powerIndex A Ω => A.variety) P.variety π) →
      d11AdditionData P) :
    ∀ p : ℕ, ∀ [Fact p.Prime], waldschmidtAllSubgroups p A :=
  d11_rank (abelian_from_references refs flux seed) A simple
    (fun P π hπ h => ⟨refs.finiteFlat P, d11_of_addition P (milne P π hπ h)⟩)
#print axioms d11_corollary
end Q484.Main
