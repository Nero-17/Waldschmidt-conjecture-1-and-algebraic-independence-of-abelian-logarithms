import Q484.HeightFull.MarkedProjectionData
namespace Q484.Height
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddSection Q484.AddGraph
open Q484.Local Q484.AddChange Q484.Projection.ProjectiveChart Q484.Height.MarkedProjection
open Q484.HeightFull
open scoped CategoryTheory.MonObj Classical
attribute [local instance] sectionAlgebra
set_option maxHeartbeats 4800000
set_option backward.isDefEq.respectTransparency false
noncomputable section
variable {L F I R : Type} [Field L] [Field F] [Algebra L F] [DecidableEq F]
  {J : I → Type}
  {G B : Over (Spec (.of L))} [GrpObj G] [IsCommMonObj G] [GrpObj B] [IsCommMonObj B]
local notation "Src" => schemePoints G (Over.mk (fieldSpecMap L F))
local notation "Tgt" => schemePoints B (Over.mk (fieldSpecMap L F))
local notation "Idx" => I ⊕ (Bool × Fin 2)

namespace MarkedProjectionData
variable (D : MarkedProjectionData G B F J)
def VectorData (v : R → Src → (Bool → Fin 2 → Tgt) → Idx → F) : Prop :=
  ∃ (A : AbelianVariety L) (E : VectorExtension A)
    (e : A.variety.left ⟶ space (Fin 3) L) (_he : IsClosedImmersion e)
    (s : ∀ i, standardObject A e i ⟶ E.total)
    (_hs : ∀ i, s i ≫ E.projection = standardMap A e i) (k : Fin E.degree)
    (H : R → Src → (Bool → Fin 2 → Tgt) → Idx → E.ambientPoints F),
    (∀ (g : F ≃ₐ[L] F) r z Y, Good (D.base z) D.marks → (∀ s i, Y s i ≠ 0) →
      ∀ i, H r (g • z) (fun s i => g • Y s i) i = changePoint E g.toAlgHom (H r z Y i)) ∧
    (∀ r z Y, Good (D.base z) D.marks → (∀ s i, Y s i ≠ 0) →
      ∀ i, ∃ hy : (E.project _ (H r z Y i)).toMul.left (⊥ : PrimeSpectrum F) ∈ e ⁻¹ᵁ U L 2,
        v r z Y i = vectorAt E (H r z Y i)
          (sectionValueAt E e s 2 (E.project _ (H r z Y i)) hy) k)

theorem vector_map (v : R → Src → (Bool → Fin 2 → Tgt) → Idx → F) (hv : D.VectorData v) :
    ∀ (g : F ≃ₐ[L] F) r z Y, Good (D.base z) D.marks → (∀ s i, Y s i ≠ 0) →
      ∀ i, g (v r z Y i) = v r (g • z) (fun s i => g • Y s i) i := by
  obtain ⟨A,E,e,he,s,hs,k,H,hm,hv⟩ := hv
  letI := he
  exact vectorMarkedGalois E e s hs k D.base D.marks v H D.base_map D.marks_map hm hv

def TorusData (v : R → Src → (Bool → Fin 2 → Tgt) → ∀ i, Labels J i → F) : Prop :=
  ∃ (T : ∀ i, J i → Type) (_a : ∀ i j, AddCommGroup (T i j))
    (_b : ∀ i j, DistribMulAction (F ≃ₐ[L] F) (T i j))
    (p : ∀ i j, T i j →+ Tgt) (ker : ∀ i j, (p i j).ker ≃+ Additive Fˣ)
    (S : ∀ i j, Tgt → T i j) (hs : ∀ i j b, p i j (S i j b) = b)
    (lift : ∀ i j, Src → T i j),
    (∀ i j z, p i j (lift i j z) = D.base z i) ∧
    (∀ (g : F ≃ₐ[L] F) i j z, lift i j (g • z) = g • lift i j z) ∧
    (∀ (g : F ≃ₐ[L] F) i j b, b ≠ 0 → b ≠ D.marks i j → b ≠ -D.marks i j →
      g • S i j b = S i j (g • b)) ∧
    (∀ (g : F ≃ₐ[L] F) i j (x y : (p i j).ker), g • x.val = y.val →
      g ((ker i j x).toMul : F) = ((ker i j y).toMul : F)) ∧
    v = hpMarkedTor p ker S hs lift

theorem torus_map (v : R → Src → (Bool → Fin 2 → Tgt) → ∀ i, Labels J i → F)
    (hv : D.TorusData v) :
    ∀ (g : F ≃ₐ[L] F) r z Y, Good (D.base z) D.marks → (∀ s i, Y s i ≠ 0) →
      ∀ i j, g (v r z Y i j) = v r (g • z) (fun s i => g • Y s i) i j := by
  obtain ⟨T,a,b,p,ker,S,hs,lift,proj,hl,hS,hker,rfl⟩ := hv
  letI := a
  letI := b
  exact hpMarkedTor_galois p ker S hs lift D.base D.marks proj hl D.base_map hS hker

#print axioms vector_map
#print axioms torus_map
end MarkedProjectionData
end
end Q484.Height
