import U10SameLevelWeightedRows
import Q484.Mixed.AvailFromLabels

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical
namespace Q484.OneEquation
open Q484.Geometry Q484.Readout Q484.U3Common Q484.Mixed
noncomputable section
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 1000000

private theorem emptyTorusEq10 {F : Type} [Field F] (a b : Additive (Empty → Fˣ)) :
    a = b := by
  apply Additive.toMul.injective
  funext i
  exact i.elim

variable {K : Type} [Field K] [NumberField K] {A : AbelianVariety K}
    (E : VectorExtension A) {n : ℕ}

def u10VectorLabel {F : Type} [Field F] [Algebra K F] {N : ℕ}
    (a : (Fin n → ZMod N) →+ fieldRows E.total F) :
    (Fin n ⊕ Empty → ZMod N) →+ vectorPoints E Empty F where
  toFun v := (a (fun i => v (.inl i)),0)
  map_zero' := Prod.ext (map_zero a) (emptyTorusEq10 _ _)
  map_add' v w := Prod.ext (map_add a (fun i => v (.inl i)) (fun i => w (.inl i)))
    (emptyTorusEq10 _ _)

variable (Ω : Type) [Field Ω] [Algebra K Ω] [CharZero Ω] [IsAlgClosed Ω]
    [Algebra K ℂ] (R : E.points) (per : Periods E R n)
    (N : ℕ) [NeZero N] (L : IntermediateField K Ω)

/-- The two vector objects are defined from the given row, before any
choice of extension of the specified embedding. -/
def U10VectorPeriodRow (ρ : L →ₐ[ℚ] ℂ) (Q : fieldRows E.total L)
    (a : (Fin n → ZMod N) →+ fieldRows E.total L) : Prop :=
  let label := u10VectorLabel E a
  let P : vectorPoints E Empty L := (Q,0)
  let expE := per.exp.comp per.e.toLinearMap.toAddMonoidHom
  ∃ _al : Algebra Ω ℂ, ∃ _tw : IsScalarTower K Ω ℂ,
    (∀ z : L, algebraMap Ω ℂ (algebraMap L Ω z) = ρ z) ∧
    (∀ v, vectorEmbedding E Empty (towerPoints K Ω ℂ E.total) (algebraMap Ω ℂ)
      (vectorTower E Empty L Ω (label v)) = periodValue (complexProductExp expE) N v) ∧
    Function.Injective label ∧
    (∀ y, N • y = 0 → ∃ v, label v = y) ∧
    (∀ g : L ≃ₐ[K] L, vectorAct E Empty g (N • P) = N • P) ∧
    vectorEmbedding E Empty (towerPoints K Ω ℂ E.total) (algebraMap Ω ℂ)
      (vectorTower E Empty L Ω P) = complexProductExp expE
        ((N : ℂ)⁻¹ • Sum.elim (per.e.symm per.u) (complexTorusFrame.symm (0 : Empty → ℂ))) ∧
    N • P = vectorMarked E Empty (R,0)

theorem u10VectorPeriodLabels (ρ : L →ₐ[ℚ] ℂ) (Q : fieldRows E.total L)
    (a : (Fin n → ZMod N) →+ fieldRows E.total L)
    (row : U10PeriodRow E Ω R per N L ρ Q a) :
    U10VectorPeriodRow E Ω R per N L ρ Q a := by
  unfold U10VectorPeriodRow
  intro label P expE
  obtain ⟨mulQ,_,al,tw,ext,hQ,ha⟩ := row
  letI : Algebra Ω ℂ := al
  letI : IsScalarTower K Ω ℂ := tw
  have onto : Function.Surjective expE := per.onto.comp per.e.surjective
  have ker : ∀ z, expE z = 0 ↔ ∀ i, ∃ b : ℤ, z i = b := per.integral
  let emb := vectorEmbedding E Empty (towerPoints K Ω ℂ E.total) (algebraMap Ω ℂ)
  let up := vectorTower E Empty L Ω
  have hlab (v : Fin n ⊕ Empty → ZMod N) :
      emb (up (label v)) = periodValue (complexProductExp expE) N v := by
    apply Prod.ext
    · exact ha (fun i => v (.inl i))
    · exact emptyTorusEq10 _ _
  have inj : Function.Injective label := by
    intro v w h
    apply periodMap_injective (complexProductExp (T := Empty) expE)
      (complexProductExp_ker expE ker) N
    exact (hlab v).symm.trans ((congrArg (fun y => emb (up y)) h).trans (hlab w))
  have all : ∀ y, N • y = 0 → ∃ v, label v = y := by
    intro y hy
    obtain ⟨v,hv⟩ := avail_from_labels E L expE onto ker label hlab (up y)
      (by rw [← map_nsmul,hy,map_zero])
    exact ⟨v,vectorTower_injective E Empty L Ω hv⟩
  have mult : N • P = vectorMarked E Empty (R,0) := by
    apply vectorTower_injective E Empty L Ω
    rw [map_nsmul,vectorTower_marked]
    exact Prod.ext mulQ (emptyTorusEq10 _ _)
  refine ⟨al,tw,ext,hlab,inj,all,?_,?_,mult⟩
  · intro g
    rw [mult]
    exact vectorAct_marked E Empty g (R,0)
  · apply Prod.ext
    · change towerPoints K Ω ℂ E.total (towerPoints K L Ω E.total Q) =
        per.exp (per.e ((N : ℂ)⁻¹ • per.e.symm per.u))
      rw [map_smul,LinearEquiv.apply_symm_apply]
      exact hQ
    · exact emptyTorusEq10 _ _

theorem u10VectorPeriodLabelsAll (reps : Finset (L →ₐ[ℚ] ℂ))
    (Q : ↥reps → fieldRows E.total L)
    (a : ↥reps → (Fin n → ZMod N) →+ fieldRows E.total L)
    (rows : ∀ ρ : ↥reps, U10PeriodRow E Ω R per N L ρ.val (Q ρ) (a ρ))
    (rel : ∀ ρ τ : ↥reps, GridRelabel (Q ρ) (Q τ) (a ρ) (a τ)) :
    (∀ ρ : ↥reps, U10VectorPeriodRow E Ω R per N L ρ.val (Q ρ) (a ρ)) ∧
    (∀ ρ τ : ↥reps, GridRelabel (Q ρ) (Q τ) (a ρ) (a τ)) :=
  ⟨fun ρ => u10VectorPeriodLabels E Ω R per N L ρ.val (Q ρ) (a ρ) (rows ρ),rel⟩

#print axioms u10VectorLabel
#print axioms U10VectorPeriodRow
#print axioms u10VectorPeriodLabels
#print axioms u10VectorPeriodLabelsAll
end
end Q484.OneEquation
