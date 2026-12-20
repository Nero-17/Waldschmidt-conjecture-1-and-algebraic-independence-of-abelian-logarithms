import Q484.Rank.WaldschmidtOnePower
import Q484.Geometry.Milne
namespace Q484.Rank
open Q484.Geometry CategoryTheory CategoryTheory.Limits
open scoped Classical CategoryTheory.MonObj
noncomputable section
set_option maxHeartbeats 1600000
local notation "Ω" => AlgebraicClosure ℚ

/-- The two rational maps are the inclusion and the first projection of
the inverse up to multiplication of the complementary addition isogeny. -/
def d11MilneData (P : AbelianVariety ℚ) : Prop :=
  letI := baseTopology P Ω
  ∀ H : AddSubgroup (P.pointsOver Ω), IsClosed (H : Set (P.pointsOver Ω)) →
    IsConnected (H : Set (P.pointsOver Ω)) →
    (∀ σ : Ω ≃ₐ[ℚ] Ω, ∀ y ∈ H, σ • y ∈ H) → H ≠ ⊤ →
    ∃ (B : AbelianVariety ℚ) (i : B.variety ⟶ P.variety) (r : P.variety ⟶ B.variety)
      (_hi : IsMonHom i) (_hr : IsMonHom r) (n : ℕ), 0 < n ∧
      Set.range (mapFieldPoints (L := Ω) i) = (H : Set (P.pointsOver Ω)) ∧
      ∀ x : B.pointsOver Ω, mapFieldPoints (L := Ω) r (mapFieldPoints (L := Ω) i x) = n • x

theorem d11_annihilators (P : AbelianVariety ℚ) (flat : P.MilneFiniteFlat)
    (data : d11MilneData P) : rationalAnnihilators P Ω := by
  letI := baseTopology P Ω
  intro H hc hk hg hp
  obtain ⟨B,i,r,hi,hr,n,hn,him,hri⟩ := data H hc hk hg hp
  let a := mapFieldPoints (L := Ω) i
  let b := mapFieldPoints (L := Ω) r
  let q : endRing P Ω :=
    ⟨a.comp b, r ≫ i, inferInstance, fun x => congrArg Additive.ofMul (Category.assoc x.toMul r i)⟩
  refine ⟨n • (1 : endRing P Ω) - q, ?_, ?_⟩
  · intro hz
    apply hp
    apply top_unique
    intro y _
    obtain ⟨x,rfl⟩ := P.milne_surjective_over Ω flat n hn y
    have h := congrArg (fun s : endRing P Ω => s.val x) (sub_eq_zero.mp hz)
    change n • x = a (b x) at h
    change n • x ∈ (H : Set (P.pointsOver Ω))
    rw [← him]
    exact ⟨b x,h.symm⟩
  · intro y hy
    have hy' : y ∈ Set.range a := by rw [show Set.range a = _ from him]; exact hy
    obtain ⟨x,rfl⟩ := hy'
    change n • a x - a (b (a x)) = 0
    rw [show b (a x) = n • x from hri x, map_nsmul, sub_self]

theorem d11_rank (main : allPlacesAbelianLogarithm) (A : AbelianVariety ℚ)
    (simple : simpleOnGeometricSubgroups A Ω) [Module.Finite ℤ A.points]
    (milne : ∀ (P : AbelianVariety ℚ)
      (π : powerIndex A Ω → (P.variety ⟶ A.variety)),
      (∀ i, IsMonHom (π i)) →
      IsLimit (Fan.mk (f := fun _ : powerIndex A Ω => A.variety) P.variety π) →
      P.MilneFiniteFlat ∧ d11MilneData P) :
    ∀ p : ℕ, ∀ [Fact p.Prime], waldschmidtAllSubgroups p A := by
  apply waldschmidt_of_rationalAnnihilators main A simple
  intro P π hπ h
  obtain ⟨flat,data⟩ := milne P π hπ h
  exact d11_annihilators P flat data

#print axioms d11_rank
end
end Q484.Rank
