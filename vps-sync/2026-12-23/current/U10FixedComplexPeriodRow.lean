import U10VectorRootRelabel
import Q484.OneEquation.LayerRows

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical
namespace Q484.OneEquation
open Q484.Geometry Q484.Readout Q484.U3Common Q484.Mixed Q484.Smooth
noncomputable section
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 1000000

variable {K : Type} [Field K] [NumberField K] {A : AbelianVariety K}
    (E : VectorExtension A) {n : ℕ}
    (Ω : Type) [Field Ω] [Algebra K Ω] [CharZero Ω] [IsAlgClosed Ω]
    [Algebra K ℂ] (L : IntermediateField K Ω)

private def u10ViaArrow (al : Algebra Ω ℂ) (tw : letI := al; IsScalarTower K Ω ℂ) :
    Over.mk (fieldSpecMap K ℂ) ⟶ Over.mk (fieldSpecMap K L) := by
  letI := al
  letI : IsScalarTower K Ω ℂ := tw
  exact towerArrow K Ω ℂ ≫ towerArrow K L Ω

private def u10ViaPoint (al : Algebra Ω ℂ) (tw : letI := al; IsScalarTower K Ω ℂ)
    (P : vectorPoints E Empty L) : vectorPoints E Empty ℂ := by
  letI := al
  letI : IsScalarTower K Ω ℂ := tw
  exact vectorEmbedding E Empty (towerPoints K Ω ℂ E.total) (algebraMap Ω ℂ)
    (vectorTower E Empty L Ω P)

private theorem u10ViaPoint_fst (al : Algebra Ω ℂ) (tw : letI := al; IsScalarTower K Ω ℂ)
    (P : vectorPoints E Empty L) :
    (u10ViaPoint E Ω L al tw P).1 = restrictPoints E.total (u10ViaArrow Ω L al tw) P.1 := by
  letI := al
  letI : IsScalarTower K Ω ℂ := tw
  change Additive.ofMul (towerArrow K Ω ℂ ≫ towerArrow K L Ω ≫ P.1.toMul) =
    Additive.ofMul ((towerArrow K Ω ℂ ≫ towerArrow K L Ω) ≫ P.1.toMul)
  rw [Category.assoc]

variable [fixed : Algebra Ω ℂ] [tower : IsScalarTower K Ω ℂ]

private theorem u10ViaPoint_eq (al : Algebra Ω ℂ) (tw : letI := al; IsScalarTower K Ω ℂ)
    (agree : ∀ z : L, (@algebraMap Ω ℂ _ _ fixed) (algebraMap L Ω z) =
      (@algebraMap Ω ℂ _ _ al) (algebraMap L Ω z)) (P : vectorPoints E Empty L) :
    u10ViaPoint E Ω L fixed tower P = u10ViaPoint E Ω L al tw P := by
  have arr : u10ViaArrow Ω L fixed tower = u10ViaArrow Ω L al tw := by
    apply Over.OverMorphism.ext
    change Spec.map (CommRingCat.ofHom (@algebraMap Ω ℂ _ _ fixed)) ≫
        Spec.map (CommRingCat.ofHom (algebraMap L Ω)) =
      Spec.map (CommRingCat.ofHom (@algebraMap Ω ℂ _ _ al)) ≫
        Spec.map (CommRingCat.ofHom (algebraMap L Ω))
    rw [← Spec.map_comp,← Spec.map_comp]
    apply congrArg Spec.map
    ext z
    exact agree z
  apply Prod.ext
  · rw [u10ViaPoint_fst,u10ViaPoint_fst,arr]
  · apply Additive.toMul.injective
    funext i
    exact i.elim

theorem u10FixedComplexPeriodRow (R : E.points) (per : Periods E R n)
    (m k p d : ℕ) [NeZero (m^(k+1))] (hp : ¬ p ∣ m^(k+1))
    (β : Type) (σ₀ : L →ₐ[ℚ] ℂ) (imag : K)
    (hbase : ∀ z : K, σ₀ (algebraMap K L z) = algebraMap K ℂ z)
    (him : σ₀ (algebraMap K L imag) = Complex.I)
    (chars : SameLevelCharacters (m^(k+1)) (k+1) d β σ₀.toRingHom)
    (reps : Finset (L →ₐ[ℚ] ℂ))
    (complete : ∀ ρ, ρ ∈ reps ↔ ∃ τ : L →ₐ[K] ℂ, τ.restrictScalars ℚ = ρ)
    (Q : ↥reps → fieldRows E.total L)
    (a : ↥reps → (Fin n → ZMod (m^(k+1))) →+ fieldRows E.total L)
    (rows : ∀ ρ : ↥reps, U10PeriodRow E Ω R per (m^(k+1)) L ρ.val (Q ρ) (a ρ))
    (rel : ∀ ρ τ : ↥reps, GridRelabel (Q ρ) (Q τ) (a ρ) (a τ)) :
    let N := m^(k+1)
    let expE := per.exp.comp per.e.toLinearMap.toAddMonoidHom
    let u₀ := Sum.elim (per.e.symm per.u) (complexTorusFrame.symm (0 : Empty → ℂ))
    ¬ p ∣ N ∧ ∃ ρ : ↥reps,
      (∀ z : L, ρ.val z = algebraMap Ω ℂ (z : Ω)) ∧
      (∀ z : K, ρ.val (algebraMap K L z) = algebraMap K ℂ z) ∧
      ρ.val (algebraMap K L imag) = Complex.I ∧
      ∃ ζ' : L, ρ.val ζ' = ZMod.stdAddChar (1 : ZMod N) ∧ ζ' ^ N = 1 ∧
      let P : vectorPoints E Empty L := (Q ρ,0)
      let label := u10VectorLabel E (a ρ)
      N • P = vectorMarked E Empty (R,0) ∧
      vectorEmbedding E Empty (towerPoints K Ω ℂ E.total) (algebraMap Ω ℂ)
        (vectorTower E Empty L Ω P) = complexProductExp expE ((N : ℂ)⁻¹ • u₀) ∧
      (∀ w, vectorEmbedding E Empty (towerPoints K Ω ℂ E.total) (algebraMap Ω ℂ)
        (vectorTower E Empty L Ω (label w)) = periodValue (complexProductExp expE) N w) ∧
      Function.Injective label ∧ (∀ y, N • y = 0 → ∃ w, label w = y) ∧
      (∀ g : L ≃ₐ[K] L, vectorAct E Empty g (N • P) = N • P) := by
  intro N expE u₀
  let τ := (IsScalarTower.toAlgHom K Ω ℂ).comp L.val
  let ρ : ↥reps := ⟨τ.restrictScalars ℚ,(complete _).mpr ⟨τ,rfl⟩⟩
  have base (z : K) : ρ.val (algebraMap K L z) = algebraMap K ℂ z := τ.commutes z
  obtain ⟨_,_,_,_,_,_,_,_,_,_,family⟩ :=
    u10VectorRootRelabel E Ω R per N L (k+1) d β σ₀ chars reps Q a rows rel
  obtain ⟨row,_,ζ',_,std,root,_⟩ := family ρ
  refine ⟨hp,ρ,fun _ => rfl,base,(base imag).trans ((hbase imag).symm.trans him),ζ',std,root,?_⟩
  intro P label
  have fixedRow (z : L) :
      (@algebraMap Ω ℂ _ _ fixed) (algebraMap L Ω z) = ρ.val z := rfl
  obtain ⟨al,tw,ext,hlab,hi,ho,hf,hdiv,mult⟩ := row
  -- Only the restrictions to the chosen field agree.
  have same (x : vectorPoints E Empty L) :
      u10ViaPoint E Ω L fixed tower x = u10ViaPoint E Ω L al tw x :=
    u10ViaPoint_eq (fixed := fixed) (tower := tower) E Ω L al tw
      (fun z => (fixedRow z).trans (ext z).symm) x
  refine ⟨mult,?_,?_,hi,ho,hf⟩
  · exact (same P).trans hdiv
  · intro w
    exact (same (label w)).trans (hlab w)

#print axioms u10FixedComplexPeriodRow
end
end Q484.OneEquation
