import JStage1705Chart
open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain Filter Finset
open Q484.Geometry Q484.Division Q484.Readout Q484.Local
open scoped CategoryTheory.MonObj Classical Fin.CommRing

namespace Q484.Main
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
open Q484.Scales Q484.Criterion

open Q484.Projection.ProjectiveChart Q484.PositiveSection

open Q484.Projection Q484.AddSection Q484.AddGraph Q484.AddChange


private theorem recovery091_pull {α : Type} [Fintype α] (e : α ≃ α) (P : α → Prop) [DecidablePred P] :
    (univ.filter fun x => ¬ P (e x)).card = (univ.filter fun y => ¬ P y).card := by
  classical
  have eq : (univ.filter fun x => ¬ P (e x)) =
      (univ.filter fun y => ¬ P y).map e.symm.toEmbedding := by
    ext x
    constructor
    · intro h
      exact mem_map.mpr ⟨e x, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp h).2⟩,
        e.symm_apply_apply x⟩
    · intro h
      obtain ⟨y,hy,rfl⟩ := mem_map.mp h
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      change ¬ P (e (e.symm y))
      rw [e.apply_symm_apply]
      exact (mem_filter.mp hy).2
  rw [eq, card_map]

private theorem recovery091_loss {α : Type} [Fintype α] (P R : α → Prop) [DecidablePred P] [DecidablePred R] :
    (univ.filter fun x => ¬ (P x ∧ R x)).card ≤
      (univ.filter fun x => ¬ P x).card + (univ.filter fun x => ¬ R x).card := by
  refine le_trans (card_le_card ?_) (card_union_le _ _)
  intro x hx
  by_cases h : P x
  · exact mem_union.mpr (.inr (mem_filter.mpr ⟨mem_univ _, fun r => (mem_filter.mp hx).2 ⟨h,r⟩⟩))
  · exact mem_union.mpr (.inl (mem_filter.mpr ⟨mem_univ _, h⟩))

theorem gridSelection.recovery091MarkedMask {K F : Type} [Field K] [NumberField K]
    [Field F] [NumberField F] [Algebra K F]
    {A : AbelianVariety K} {E : VectorExtension A} {n N : ℕ} [NeZero N]
    {base : fieldSource K ⟶ E.total} {J : Type} [Fintype J]
    (C : RegularChart E.total base J)
    (Q : fieldRows E.total F) (label : (Fin n → ZMod N) →+ fieldRows E.total F)
    (place : Ideal (𝓞 K)) [place.IsMaximal] (p : ℕ) [Fact p.Prime]
    [place.LiesOver (Ideal.span {(p : ℤ)})]
    {L : Type} [NontriviallyNormedField L] [Algebra K L]
    (σ : ↥(receivingPlaces F place) → F →ₐ[K] L)
    (b : ↥(receivingPlaces F place) → Fin n → ZMod N)
    {I : Type} (f : A.variety.left ⟶ space I K) (i : I)
    (hV : E.projection.left ⁻¹ᵁ (f ⁻¹ᵁ U K i) ≤ C.U) (B : ℝ)
    (rows : ∀ accept : ↥(receivingPlaces F place) → FullGrid (Fin n) N → Prop,
      (∀ w y, accept w y → ∀ j, inChart ((projectAmbient E L (receivingPoints E (σ w) (gridBlock 0 label y j))).toMul.left ≫ f) i) →
      (∀ w x, accept w (discShear (b w) x) → ∀ j, rowBound E C.U C.coord B
        (receivingPoints E (σ w) (gridBlock Q label x j))) ∧
      (∀ w y, accept w y → ∀ j, rowBound E C.U C.coord B
        (receivingPoints E (σ w) (gridBlock 0 label y j))))
    (g s c e₀ height Cinc : ℕ) (H G : ℝ)     (sel : gridSelection (E := E) C Q label place p g s c e₀ height Cinc H G) :
      ∃ (q : ℕ) (accept : ↥(receivingPlaces F place) → FullGrid (Fin n) N → Prop)
        (arch : InfinitePlace F → FullGrid (Fin n) N → Prop),
      0 < q ∧ c ≤ s ∧ 3 * (s.choose (g+1) * (Fintype.card (Option (Fin n))*Cinc)) < N^2 ∧
      3 * (s*s) < Fintype.card (Option (Fin n) → Fin n → ZMod N) ∧
      3 * ((((receivingPlaces F place).card + Fintype.card (InfinitePlace F)) *
        Fintype.card (FullGrid (Fin n) N)) * s.choose c) < q^c ∧
      (∀ w x, (univ.filter fun a : Option (Fin n) → Fin n → ZMod N =>
        ¬ accept w (x + gridTorsionEmbed (Fin n) N a)).card * q ≤
          Fintype.card (Option (Fin n) → Fin n → ZMod N)) ∧
      (∀ w x, (univ.filter fun a : Option (Fin n) → Fin n → ZMod N =>
        ¬ arch w (x + gridTorsionEmbed (Fin n) N a)).card * q ≤
          Fintype.card (Option (Fin n) → Fin n → ZMod N)) ∧
      (∀ w x, arch w x → rowHeight C Q label x w.embedding ≤ (N:ℝ)^height) ∧
      (∀ w x, accept w x → ∀ (hx : chartKeep C Q label x) j t,
        ‖algebraMap F (receiveField F p place ((receivingIndex F place).symm w))
          (sectionValue C.U (C.coord t) (gridBlock Q label x j).toMul.left (hx j))‖ ≤
            (p : ℝ)^e₀) ∧

      ∀ w : ↥(receivingPlaces F place),
        let chart := fun y : FullGrid (Fin n) N => ∀ j,
          ((projectAmbient E F (gridBlock 0 label y j)).toMul.left ≫ f)
            (⊥ : PrimeSpectrum F) ∈ U K i
        let mask := fun x => accept w x ∧ chart (discShear (b w) x)
        (univ.filter fun x => ¬ chart (discShear (b w) x)).card =
          (univ.filter fun y => ¬ chart y).card ∧
        (univ.filter fun x => ¬ mask x).card ≤
          (univ.filter fun x => ¬ accept w x).card + (univ.filter fun y => ¬ chart y).card ∧
        (∀ x : FullGrid (Fin n) N,
          (univ.filter fun a : Option (Fin n) → Fin n → ZMod N =>
            ¬ mask (x + gridTorsionEmbed (Fin n) N a)).card * q ≤
          Fintype.card (Option (Fin n) → Fin n → ZMod N) +
          (univ.filter fun a : Option (Fin n) → Fin n → ZMod N =>
            ¬ chart (discShear (b w) (x + gridTorsionEmbed (Fin n) N a))).card * q) ∧
        ∀ x, mask x → chartKeep C 0 label (discShear (b w) x) ∧ ∀ j,
          rowBound E C.U C.coord B (receivingPoints E (σ w) (gridBlock Q label x j)) ∧
          rowBound E C.U C.coord B
            (receivingPoints E (σ w) (gridBlock 0 label (discShear (b w) x) j)) := by
  obtain ⟨q,accept,arch,hq,hcs,hinc,hcard,hcount,ha,hb,hh,hr,hrows⟩ :=
    gridSelection.projectedMarkedRows C Q label place p σ b f i hV B rows
      g s c e₀ height Cinc H G sel
  refine ⟨q,accept,arch,hq,hcs,hinc,hcard,hcount,ha,hb,hh,hr,?_⟩
  intro w chart mask
  have he := recovery091_pull (discShear (b w)) chart
  refine ⟨he,?_,?_,fun x hx => hrows w x hx.1 hx.2⟩
  · exact (recovery091_loss (accept w) (fun x => chart (discShear (b w) x))).trans
      (Nat.add_le_add le_rfl he.le)
  · intro x
    have hl := recovery091_loss
      (fun a : Option (Fin n) → Fin n → ZMod N => accept w (x + gridTorsionEmbed (Fin n) N a))
      (fun a => chart (discShear (b w) (x + gridTorsionEmbed (Fin n) N a)))
    have hm := Nat.mul_le_mul_right q hl
    rw [Nat.add_mul] at hm
    exact hm.trans (Nat.add_le_add (ha w x) le_rfl)
end Q484.Main
