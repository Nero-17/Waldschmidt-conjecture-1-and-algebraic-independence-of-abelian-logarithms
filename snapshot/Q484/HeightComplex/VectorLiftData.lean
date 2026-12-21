import Q484.HeightComplex.VectorNatural

namespace Q484.Height.MarkedProjectionData
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddSection Q484.AddGraph
open Q484.Local Q484.AddChange Q484.Projection.ProjectiveChart Q484.Height.MarkedProjection
open scoped CategoryTheory.MonObj Classical
set_option maxHeartbeats 2800000
set_option backward.isDefEq.respectTransparency false
noncomputable section
variable {L F I R : Type} [Field L] [Field F] [Algebra L F] [CharZero F]
  {A : AbelianVariety L} (E : VectorExtension A) {N : ℕ} {J : I → Type}
  {G B : Over (Spec (.of L))} [GrpObj G] [IsCommMonObj G] [GrpObj B] [IsCommMonObj B]
local notation "Src" => schemePoints G (Over.mk (fieldSpecMap L F))
local notation "Tgt" => schemePoints B (Over.mk (fieldSpecMap L F))
local notation "Idx" => I ⊕ (Bool × Fin 2)
variable (f : I → (G ⟶ E.total)) [∀ i, IsMonHom (f i)]
  (p : B ⟶ A.variety) [IsMonHom p]

def vectorLifts (N : ℕ) (z : Src) (Y : Bool → Fin 2 → Tgt) : Idx → E.ambientPoints F :=
  Sum.elim (fun i => mapFieldPoints (f i) z)
    (fun q => pureVectorLift E N (mapFieldPoints p (Y q.1 q.2)))

theorem vectorLifts_map (hN : N ≠ 0) (g : F ≃ₐ[L] F) (z : Src) (Y : Bool → Fin 2 → Tgt)
    (i : Idx) : vectorLifts E f p N (g • z) (fun s j => g • Y s j) i =
      changePoint E g.toAlgHom (vectorLifts E f p N z Y i) := by
  cases i with
  | inl i => exact mapFieldPoints_smul (f i) g z
  | inr q =>
    change pureVectorLift E N (mapFieldPoints p (g • Y q.1 q.2)) = _
    rw [mapFieldPoints_smul, pureVectorLift_map E hN]
    rfl

theorem vectorData_of_lifts (D : MarkedProjectionData G B F J) (hN : N ≠ 0)
    (e : A.variety.left ⟶ space (Fin 3) L) [he : IsClosedImmersion e]
    (s : ∀ i, standardObject A e i ⟶ E.total)
    (hs : ∀ i, s i ≫ E.projection = standardMap A e i) (k : Fin E.degree)
    (v : R → Src → (Bool → Fin 2 → Tgt) → Idx → F)
    (hv : ∀ r z Y, Good (D.base z) D.marks → (∀ s i, Y s i ≠ 0) →
      ∀ i, ∃ hy : (E.project _ (vectorLifts E f p N z Y i)).toMul.left
        (⊥ : PrimeSpectrum F) ∈ e ⁻¹ᵁ U L 2,
        v r z Y i = vectorAt E (vectorLifts E f p N z Y i)
          (sectionValueAt E e s 2 (E.project _ (vectorLifts E f p N z Y i)) hy) k) :
    D.VectorData v := by
  exact ⟨A,E,e,he,s,hs,k,fun _ => vectorLifts E f p N,
    fun g _ z Y _ _ => vectorLifts_map E f p hN g z Y,hv⟩

#print axioms vectorData_of_lifts
end
end Q484.Height.MarkedProjectionData
