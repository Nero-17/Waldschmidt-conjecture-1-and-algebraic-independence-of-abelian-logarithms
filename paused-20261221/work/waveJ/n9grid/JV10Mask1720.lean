import JStage1705Chart
open CategoryTheory AlgebraicGeometry Finset
open Q484.Geometry Q484.Division Q484.Readout Q484.Local Q484.Criterion
open Q484.Projection.ProjectiveChart
open scoped CategoryTheory.MonObj Classical Fin.CommRing
namespace Q484.Main
set_option maxHeartbeats 2000000

theorem shearMask1720 {n N : ℕ} [NeZero N] (b : Fin n → ZMod N)
    (accept chart both : FullGrid (Fin n) N → Prop)
    [DecidablePred (fun x => ¬ both x)] [DecidablePred (fun x => ¬ accept x)]
    [DecidablePred (fun y => ¬ chart y)]
    (h : ∀ x, accept x → chart (discShear b x) → both x) :
    (univ.filter fun x => ¬ both x).card ≤
      (univ.filter fun x => ¬ accept x).card + (univ.filter fun y => ¬ chart y).card := by
  classical
  let bad := univ.filter fun y => ¬ chart y
  let missed := univ.filter fun x => ¬ accept x
  have sub : (univ.filter fun x => ¬ both x) ⊆
      missed ∪ bad.map (discShear b).symm.toEmbedding := by
    intro x hx
    have hn := (mem_filter.mp hx).2
    by_cases ha : accept x
    · exact mem_union.mpr (.inr (mem_map.mpr
        ⟨discShear b x,mem_filter.mpr ⟨mem_univ _,fun hy => hn (h x ha hy)⟩,
          (discShear b).symm_apply_apply x⟩))
    · exact mem_union.mpr (.inl (mem_filter.mpr ⟨mem_univ _,ha⟩))
  have hc := (card_le_card sub).trans (card_union_le _ _)
  rw [card_map] at hc
  exact hc

theorem shearRowLoss1720 {K F L I : Type} [Field K] [Field F] [Algebra K F]
    [NontriviallyNormedField L] [Algebra K L] {A : AbelianVariety K} (E : VectorExtension A)
    {n N : ℕ} [NeZero N] (Q : fieldRows E.total F)
    (label : (Fin n → ZMod N) →+ fieldRows E.total F)
    (σ : F →ₐ[K] L) (b : Fin n → ZMod N) (f : A.variety.left ⟶ space I K) (i : I)
    {base : fieldSource K ⟶ E.total} {J : Type} [Fintype J] (C : RegularChart E.total base J)
    (B : ℝ) (accept : FullGrid (Fin n) N → Prop) :
    let chart := fun y : FullGrid (Fin n) N => ∀ j,
      ((projectAmbient E F (gridBlock 0 label y j)).toMul.left ≫ f)
        (⊥ : PrimeSpectrum F) ∈ U K i
    let both := fun x : FullGrid (Fin n) N => chartKeep C 0 label (discShear b x) ∧
      ∀ j, rowBound E C.U C.coord B (receivingPoints E σ (gridBlock Q label x j)) ∧
        rowBound E C.U C.coord B (receivingPoints E σ (gridBlock 0 label (discShear b x) j))
    (∀ x, accept x → chart (discShear b x) → both x) →
    (univ.filter fun x => ¬ both x).card ≤ (univ.filter fun x => ¬ accept x).card +
      (univ.filter fun y => ¬ chart y).card := by
  intro chart both h
  apply @shearMask1720 n N _ b accept chart both _ _ _ h
end Q484.Main


