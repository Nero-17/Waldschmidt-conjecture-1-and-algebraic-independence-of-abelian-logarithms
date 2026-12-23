import JV10Translate1720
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


theorem gridSelection.recovery097TranslatedRows {K F : Type} [Field K] [NumberField K]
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
        let both := fun x : FullGrid (Fin n) N =>
          chartKeep C 0 label (discShear (b w) x) ∧ ∀ j,
          rowBound E C.U C.coord B (receivingPoints E (σ w) (gridBlock Q label x j)) ∧
          rowBound E C.U C.coord B
            (receivingPoints E (σ w) (gridBlock 0 label (discShear (b w) x) j))
        (∀ x, accept w x → chart (discShear (b w) x) → both x) ∧
        ∀ x : FullGrid (Fin n) N,
          (univ.filter fun a : Option (Fin n) → Fin n → ZMod N =>
            ¬ both (x + gridTorsionEmbed (Fin n) N a)).card * q ≤
          Fintype.card (Option (Fin n) → Fin n → ZMod N) +
          (univ.filter fun a : Option (Fin n) → Fin n → ZMod N =>
            ¬ chart (discShear (b w) x + gridTorsionEmbed (Fin n) N a)).card * q := by
  obtain ⟨q,accept,arch,hq,hcs,hinc,hcard,hcount,ha,hb,hh,hr,hrows⟩ :=
    gridSelection.projectedMarkedRows C Q label place p σ b f i hV B rows
      g s c e₀ height Cinc H G sel
  refine ⟨q,accept,arch,hq,hcs,hinc,hcard,hcount,ha,hb,hh,hr,?_⟩
  intro w chart both
  refine ⟨hrows w, ?_⟩
  intro x
  have budget := translatedShearBudget1720 (b w) q (accept w) chart both (ha w) (hrows w) x
  have canon (p : (Option (Fin n) → Fin n → ZMod N) → Prop) [d : DecidablePred p] :
      (univ.filter p).card = (@Finset.filter _ p (fun _ => Classical.propDecidable _) univ).card := by
    apply congrArg Finset.card
    ext a
    simp only [Finset.mem_filter]
  simp only [canon] at budget ⊢
  exact budget
end Q484.Main
