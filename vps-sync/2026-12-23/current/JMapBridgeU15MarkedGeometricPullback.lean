import JMapBridgeU15MarkedPointAction
import JMapBridgeU15GeometricArrowComm

namespace Q484.CrystalFull
open Q484.Crystal MvPolynomial IsLocalRing CategoryTheory
universe u v w
set_option maxHeartbeats 4800000

/-- U15comm, TeX 2858–2863. At the reference-column comparison call
u15MarkedGeometricPullback with the reduction D,U,b,gb and marks of
Q484Recovery052. Supply inj, coords, fixed and compat from the same
q-power Frobenius and denominator charts. Instantiate β, φ, pts and
discharge hb, hσ, hβφ, hφβ, faithful for these two geometric composites.
Use the transport crystal F and its single column x to replace hα and h₀
by the identifications of Aα and F(0). Remove these bridge parameters at
the U15comm call and recheck with the restored geometric data. -/
theorem u15MarkedGeometricPullback {R : Type*} [CommRing R] [IsLocalRing R]
    [DecidableEq (ResidueField R)]
    (D : WeierstrassCurve (ResidueField R)) [D.toAffine.IsElliptic]
    [Infinite D.toAffine.Point] (U : Bool × Bool → MvPolynomial Bool R)
    (b : AddMonoid.End D.toAffine.Point)
    (gb : represents D (MvPolynomial.map (residue R) ∘ U) b)
    {I : Type*} [Finite I] (marks : I → D.toAffine.Point)
    (σ : AddMonoid.End D.toAffine.Point) (inj : Function.Injective σ)
    (p n q : ℕ) [Fact p.Prime] [CharP (ResidueField R) p] (hq : q = p ^ n)
    (coords : ∀ z : D.toAffine.Point, z ≠ 0 → ∀ j,
      affineCoords D.toAffine (σ z) j = (affineCoords D.toAffine z j)^q)
    (fixed : ∀ t m, residue R ((U t).coeff m) = (residue R ((U t).coeff m))^q)
    {C : Type v} [Category.{w} C] {X : C} {L : Type u} [CommRing L]
    (β φ : X ⟶ X) (pts : (X ⟶ X) → (D.toAffine.Point →+ D.toAffine.Point))
    (hb : pts β = b) (hσ : pts φ = σ)
    (hβφ : pts (β ≫ φ) = (pts φ).comp (pts β))
    (hφβ : pts (φ ≫ β) = (pts β).comp (pts φ))
    (faithful : pts (β ≫ φ) = pts (φ ≫ β) → β ≫ φ = φ ≫ β)
    (F : Cᵒᵖ ⥤ ModuleCat.{u} L) (x : (L × L) ≃ₗ[L] F.obj (.op X))
    (Aα F₀ : Matrix (Fin 2) (Fin 2) L)
    (hα : arrowCrysMatrix F x x β = Aα) (h₀ : arrowCrysMatrix F x x φ = F₀) :
    let good := fun z : D.toAffine.Point => z ≠ 0 ∧ b z ≠ 0 ∧ ∀ j : Bool,
      MvPolynomial.eval (affineCoords D.toAffine z) (MvPolynomial.map (residue R) (U (true,j))) ≠ 0 ∧
      ∀ t : Bool → R, affineCoords D.toAffine z = residue R ∘ t →
        IsUnit (MvPolynomial.eval t (U (true,j)))
    let graph := fun z => onGraph D.toAffine
      (fun j => MvPolynomial.map (residue R) (U (false,j)))
      (fun j => MvPolynomial.map (residue R) (U (true,j))) z (b z)
    (∀ z, good z → graph z) →
    (∀ z, b (σ z) = σ (b z)) ∧
    (∃ y w : D.toAffine.Point, (good y ∧ graph y) ∧ (good w ∧ graph w) ∧
      (∀ i, good (marks i + w) ∧ graph (marks i + w)) ∧
      (∀ z, (good (z+y) ∧ graph (z+y)) ∨ (good (z+w) ∧ graph (z+w))) ∧
      (PrimeSpectrum.basicOpen (pdFx D.toAffine) : Set (PrimeSpectrum D.toAffine.CoordinateRing)) ∪
        (PrimeSpectrum.basicOpen (pdFy D.toAffine) : Set (PrimeSpectrum D.toAffine.CoordinateRing)) = Set.univ) ∧
    β ≫ φ = φ ≫ β ∧ Aα * F₀ = F₀ * Aα := by
  intro good graph compat
  subst q
  obtain ⟨pointwise,cover⟩ :=
    u15MarkedPointAction D U b gb marks σ inj p n coords fixed compat
  have marked : AddMonoidHom.comp b σ = AddMonoidHom.comp σ b :=
    AddMonoidHom.ext pointwise
  have geom : β ≫ φ = φ ≫ β := by
    apply faithful
    rw [hβφ,hφβ,hb,hσ,marked]
  refine ⟨pointwise,cover,geom,?_⟩
  rw [← hα,← h₀]
  exact u15GeometricArrowComm (P := D.toAffine.Point) β φ pts b σ
    hb hσ hβφ hφβ faithful marked F x

#print axioms u15MarkedGeometricPullback
end Q484.CrystalFull
