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

/-- The original selection supplies both place bounds with one counting parameter. -/
theorem gridSelection.pivotMarkedRows1720 {K F : Type} [Field K] [NumberField K]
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
      ∀ w x, accept w x →
        (∀ u ∈ Set.range (fun j : Option (Fin n) =>
          j.elim (x.2.1 + x.1.val • b w) x.2.2),
          ∃ (k : I) (hk : inChart ((projectAmbient E L
            (receivingPoints E (σ w) (label u))).toMul.left ≫ f) k),
            affineCoord ((projectAmbient E L
              (receivingPoints E (σ w) (label u))).toMul.left ≫ f) k hk i ≠ 0) →
        chartKeep C 0 label (discShear (b w) x) ∧ ∀ j, rowBound E C.U C.coord B (receivingPoints E (σ w) (gridBlock Q label x j)) ∧
          rowBound E C.U C.coord B
            (receivingPoints E (σ w) (gridBlock 0 label (discShear (b w) x) j)) := by
  obtain ⟨q,accept,arch,hq,hcs,hinc,hcard,hcount,ha,hb,hh,hr,hrows⟩ :=
    gridSelection.projectedMarkedRows C Q label place p σ b f i hV B rows
      g s c e₀ height Cinc H G sel
  refine ⟨q,accept,arch,hq,hcs,hinc,hcard,hcount,ha,hb,hh,hr,?_⟩
  intro w x hx hcoord
  apply hrows w x hx
  intro j
  apply (Q484.Mixed.receiving_chart_iff E f i (σ w) _).mp
  let u := j.elim (x.2.1 + x.1.val • b w) x.2.2
  have heq : gridBlock 0 label (discShear (b w) x) j = label u := by
    cases j with
    | none =>
      change x.1.val • (0 : fieldRows E.total F) + label (x.2.1 + x.1.val • b w) =
        label (x.2.1 + x.1.val • b w)
      rw [smul_zero,zero_add]
    | some a => rfl
  rw [heq]
  obtain ⟨k,hk,hne⟩ := hcoord u ⟨j,rfl⟩
  exact (affineCoord_ne _ k hk i).mp hne
end Q484.Main
