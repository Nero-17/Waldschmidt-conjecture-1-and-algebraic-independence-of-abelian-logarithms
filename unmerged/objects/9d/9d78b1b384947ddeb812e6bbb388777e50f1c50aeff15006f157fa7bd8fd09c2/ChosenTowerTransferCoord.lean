import Q484.HeightComplex.RankArchDiskCoord
import Q484.SignedFull.DirectPsiManyGeneratorPoint
namespace Q484.HeightFull
open NumberField CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddSection Q484.AddGraph
open Q484.Local Q484.AddChange Q484.Projection.ProjectiveChart Q484.Height.MarkedProjection
open scoped CategoryTheory.MonObj Classical
open Q484.Height Q484.HeightGrid Q484.Height.IntegralTorus Q484.Height.MarkedProjectionData
open Q484.Crystal Q484.CrystalFull Q484.Main
attribute [local instance] sectionAlgebra
set_option maxHeartbeats 3600000
set_option maxRecDepth 12000
set_option synthInstance.maxSize 8192
noncomputable section
variable {L F : Type} [Field L] [NumberField L] [Field F] [Algebra L F] [CharZero F]
    [DecidableEq F] {A : AbelianVariety L} (Ext : VectorExtension A)
    (e : A.variety.left ⟶ space (Fin 3) L) [IsClosedImmersion e]
    (s : ∀ i, standardObject A e i ⟶ Ext.total) (c : L)
    (k : Fin Ext.degree) {N : ℕ} [NeZero N]
    (E D : WeierstrassCurve.Affine F) [E.IsElliptic] [D.IsElliptic]
    (h1 : D.a₁ = 0) (h2 : D.a₂ = 0) (h3 : D.a₃ = 0)
    (h4 : D.a₄ = -E.c₄/48) (h6 : D.a₆ = -E.c₆/864)
    (aff : A.pointsOver F ≃+ D.Point)
    (compat : ∀ z x y h, aff z = .some x y h →
      ∃ hy : z.toMul.left (⊥ : PrimeSpectrum F) ∈ e ⁻¹ᵁ U L 2, pivotRatios e 2 z hy = ![x,y,1])

open Q484.Signed.Direct Q484.Upper
variable [Algebra L ℂ]
include compat h1 h2 h3 h4 h6 in
theorem chosenTowerTransferCoord
    (β : killedBy N (A.pointsOver F) ≃+ ZMod N × ZMod N)
    (he : e ≫ projection (Fin 3) L = A.variety.hom) (a d : L)
    (image : Set.range e = ↑(vectorCubicSet a d))
    (g₂ : L) (data : MarkedArchClassical Ext e s c g₂)
    (σ : F →ₐ[L] ℂ) (deg : Ext.degree = 1) (hc : c ≠ 0)
    (hs : ∀ i, s i ≫ Ext.projection = standardMap A e i)
    (b : D.Point → F)
    (law : JetModelSlopeLaw D E (centerRestrict N (gridModelEquiv E D h1 h2 h3 h4 h6)) b) :
    ∀ {I : Type} [LinearOrder I] {d₀ : ℕ} [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))]
    (ix : Fin d₀ ≃ Col I (PairIndex I)) (root : ZMod N → F),
    let lab := chosenTowerLabel Ext e β
    let lab' := (centerRestrict N aff).symm.trans β
    let coord := chosenTowerCoord Ext e s c k (N:=N) (F:=F)
    let coord' := psiManyCoord D E (centerRestrict N (gridModelEquiv E D h1 h2 h3 h4 h6)) b
    let φ := (killedBy N D.Point).subtype.comp (rankArchDiskProj Ext e D aff N).toAddMonoidHom
    (∀ a, φ (lab.symm a).val = (lab'.symm a).val) ∧
    (∀ (w : Multiplicative (Fin d₀ → ZMod N)) (i : I),
      φ (chosenManyGeneratorBase (fun _ : PsiAxis I => lab) (w.toAdd ∘ ix.symm) (.inl i)) =
        chosenManyGeneratorBase (fun _ : PsiAxis I => lab') (w.toAdd ∘ ix.symm) (.inl i)) ∧
    (∀ w : Multiplicative (Fin d₀ → ZMod N),
      chosenManyGeneratorPoint ix (fun _ : PsiAxis I => lab) (fun _ => coord) root w =
      chosenManyGeneratorPoint ix (fun _ : PsiAxis I => lab') (fun _ => coord') root w) := by
  intro I _ d₀ _ _ ix root lab lab' coord coord' φ
  have hl (a : ZMod N × ZMod N) : φ (lab.symm a).val = (lab'.symm a).val :=
    rankArchDiskBetti Ext e D aff β a
  have hbase (v : Col I (PairIndex I) → ZMod N) (i : PsiAxis I) :
      φ (chosenGeneratorBase lab v i) = chosenGeneratorBase lab' v i := by
    rcases i with i | (i | i)
    · exact hl ((columnSplit I N v).1.2.1 i)
    · let Y := (columnSplit I N v).2.2
      exact hl (Y 0 i,Y 1 i)
    · let Y := (columnSplit I N v).2.1
      exact hl (Y 0 i,Y 1 i)
  refine ⟨hl,fun w i => hbase (w.toAdd ∘ ix.symm) (.inl i),?_⟩
  intro w
  funext j
  rcases j with _ | (⟨i,r⟩ | _)
  · rfl
  · let v := w.toAdd ∘ ix.symm
    change coord (chosenGeneratorBase lab v i) r = coord' (chosenGeneratorBase lab' v i) r
    rw [← hbase v i]
    exact congrFun (rankArchDiskCoord Ext e s c k E D h1 h2 h3 h4 h6 aff compat β he a d image
      g₂ data σ deg hc hs b law (chosenGeneratorBase lab v i)) r
  · rfl
#print axioms chosenTowerTransferCoord
end
end Q484.HeightFull
