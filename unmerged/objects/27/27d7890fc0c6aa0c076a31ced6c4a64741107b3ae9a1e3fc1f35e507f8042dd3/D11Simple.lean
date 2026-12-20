import Q484.Rank.D11Addition
namespace Q484.Rank
open CategoryTheory AlgebraicGeometry Q484.Geometry
open scoped Classical CategoryTheory.MonObj
local notation "Ω" => AlgebraicClosure ℚ
set_option maxHeartbeats 2000000

def d11ClosedDescent (P : AbelianVariety ℚ) : Prop :=
  letI := baseTopology P Ω
  ∀ H : AddSubgroup (P.pointsOver Ω), IsClosed (H : Set (P.pointsOver Ω)) →
    IsConnected (H : Set (P.pointsOver Ω)) →
    (∀ σ : Ω ≃ₐ[ℚ] Ω, ∀ y ∈ H, σ • y ∈ H) → H ≠ ⊤ →
    ∃ (B : AbelianVariety ℚ) (i : B.variety ⟶ P.variety) (_hi : IsMonHom i),
      IsClosedImmersion i.left ∧ (mapFieldPoints (L := Ω) i).range = H

def d11ClosedSimple (A : AbelianVariety ℚ) : Prop :=
  ∀ (B : AbelianVariety ℚ) (i : B.variety ⟶ A.variety) [IsMonHom i],
    IsClosedImmersion i.left → (mapFieldPoints (L := Ω) i).range = ⊥ ∨
      (mapFieldPoints (L := Ω) i).range = ⊤

theorem d11_simple (A : AbelianVariety ℚ) (h : d11ClosedSimple A)
    (desc : d11ClosedDescent A) : simpleOnGeometricSubgroups A Ω := by
  letI := baseTopology A Ω
  intro H hc hk hg
  by_cases hp : H = ⊤
  · exact Or.inr hp
  obtain ⟨B,i,hi,hcl,him⟩ := desc H hc hk hg hp
  rw [← him]
  exact h B i hcl

def d11ComplementMaps (P : AbelianVariety ℚ) : Prop :=
  ∀ (B : AbelianVariety ℚ) (i : B.variety ⟶ P.variety) [IsMonHom i],
    IsClosedImmersion i.left → ∃ (W : AbelianVariety ℚ) (j : B.variety ⟶ W.variety)
      (q : W.variety ⟶ B.variety) (a : W.variety ⟶ P.variety)
      (u : P.variety ⟶ W.variety) (_hj : IsMonHom j) (_hq : IsMonHom q)
      (_ha : IsMonHom a) (_hu : IsMonHom u) (n : ℕ), 0 < n ∧
      j ≫ a = i ∧ j ≫ q = 𝟙 _ ∧ a ≫ u = W.multiplication n

theorem d11_closed_addition (P : AbelianVariety ℚ) (desc : d11ClosedDescent P)
    (milne : d11ComplementMaps P) : d11AdditionData P := by
  letI := baseTopology P Ω
  intro H hc hk hg hp
  obtain ⟨B,i,hi,hcl,him⟩ := desc H hc hk hg hp
  obtain ⟨W,j,q,a,u,hj,hq,ha,hu,n,hn,hja,hjq,hau⟩ := milne B i hcl
  subst i
  refine ⟨B,W,j,q,a,u,hj,hq,ha,hu,n,hn,?_,hjq,hau⟩
  exact congrArg (fun S : AddSubgroup (P.pointsOver Ω) => (S : Set (P.pointsOver Ω))) him

theorem d11_closed_rank (main : allPlacesAbelianLogarithm) (A : AbelianVariety ℚ)
    (simple : d11ClosedSimple A) [Module.Finite ℤ A.points]
    (desc : ∀ P : AbelianVariety ℚ, d11ClosedDescent P)
    (milne : ∀ P : AbelianVariety ℚ, d11ComplementMaps P)
    (flat : ∀ P : AbelianVariety ℚ, P.MilneFiniteFlat) :
    ∀ p : ℕ, ∀ [Fact p.Prime], waldschmidtAllSubgroups p A :=
  d11_rank main A (d11_simple A simple (desc A))
    (fun P _ _ _ => ⟨flat P, d11_of_addition P (d11_closed_addition P (desc P) (milne P))⟩)
#print axioms d11_closed_rank
end Q484.Rank
