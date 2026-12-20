import Q484.Local.ReceivingAcceptance
import Q484.PositiveSection.LetterGoodArchPower
open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain Filter Finset
open Q484.Geometry Q484.Division Q484.Readout Q484.Main
open scoped CategoryTheory.MonObj Classical Fin.CommRing

namespace Q484.JointCrystal
open Q484.Local Q484.PositiveSection Q484.Scales Q484.Projection.ProjectiveChart
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

theorem curvePowerTests {K Ω L : Type} [Field K] [NumberField K] [Field Ω] [Algebra K Ω]
    [NontriviallyNormedField L] [Algebra K L] [IsAlgClosed L] [IsUltrametricDist L]
    {A : AbelianVariety K} (E : VectorExtension A) {n : ℕ}
    (e : (Fin n → L) → E.ambientPoints L) (v : Fin n → L)
    {base : fieldSource K ⟶ E.total} {J : Type} [Fintype J]
    (C : RegularChart E.total base J) (B : ℝ)
    {k : ℕ} {m : ℕ → ℕ} {D : ℕ → IntermediateField K Ω}
    {Q : ∀ r, fieldRows E.total (D r)}
    {label : ∀ r, (Fin n → ZMod (m r ^ k)) →+ fieldRows E.total (D r)}
    (p : ℕ) [Fact p.Prime] (hn : ‖(p : L)‖ = (p : ℝ)⁻¹)
    (place : Ideal (𝓞 K)) [place.IsMaximal] [place.LiesOver (Ideal.span {(p : ℤ)})]
    (heq : place = markedPlace (algebraMap K L))
    (rows : receivingRows E e v C.U C.coord B k m D Q label)
    {Idx : Type} [Fintype Idx] {degree : ℕ → ℕ} (scale : PaperScale m degree) (hk : 0 < k) (hn' : 0 < n)
    (P : E.points) (c : E.parameters (Fin n)) (hc : E.goodParameters c)
    (bost : ∀ σ : K →+* ℂ, letI := σ.toAlgebra; bostPeriods E) (f : A.variety.left ⟶ space Idx K) (i : Idx)
    (hi : f ⁻¹ᵁ U K i ≠ ⊥) (hC : (E.projection.left ≫ f) ⁻¹ᵁ U K i ≤ C.U)
    :
    ∃ (c₀ e₀ r : ℕ) (ε : ℝ), 0 < ε ∧ B ≤ (p:ℝ)^e₀ ∧ ∀ᶠ j : ℕ in atTop,
      let N := m j ^ k
      ∀ [NeZero N] [NumberField (D j)] [FiniteDimensional K (D j)],
      N • Q j = restrictPoints E.total (fieldPointArrow K (D j)) P → Function.Injective (label j) →
      ∀ {q : ℕ}, (n+1)*(2*c₀)*q ≤ N^2 → q*(n+1) ≤ ⌊(N:ℝ)^ε⌋₊ →
      ∀ X : ℝ, (N:ℝ)^r ≤ 2*Real.exp X →
      ∃ (accept : ↥(receivingPlaces (D j) place) → FullGrid (Fin n) N → Prop)
        (arch : InfinitePlace (D j) → FullGrid (Fin n) N → Prop),
        (∀ w x, (univ.filter fun a : Option (Fin n) → Fin n → ZMod N =>
            ¬ accept w (x + gridTorsionEmbed (Fin n) N a)).card * q ≤
            Fintype.card (Option (Fin n) → Fin n → ZMod N)) ∧
        (∀ w x, (univ.filter fun a : Option (Fin n) → Fin n → ZMod N =>
            ¬ arch w (x + gridTorsionEmbed (Fin n) N a)).card * q ≤
            Fintype.card (Option (Fin n) → Fin n → ZMod N)) ∧
        (∀ w x, arch w x → rowHeight C (Q j) (label j) x w.embedding ≤ 2*Real.exp X) ∧
        ∀ w x, accept w x → ∀ (hx : chartKeep C (Q j) (label j) x) u t,
        ‖algebraMap (D j) (receiveField (D j) p place ((receivingIndex (D j) place).symm w))
          (sectionValue C.U (C.coord t) (gridBlock (Q j) (label j) x u).toMul.left (hx u))‖ ≤
            (p : ℝ)^e₀ := by
  obtain ⟨c₀,e₀,hB,hr⟩ := receivingAcceptance E e v C B p hn place heq rows
  obtain ⟨ε,r,hε,ha⟩ := letterGoodArchPower C P c hc bost f i hi hC hn'
  refine ⟨c₀,e₀,r,ε,hε,hB,?_⟩
  have top : Tendsto (fun j => m j ^ k) atTop atTop :=
    tendsto_atTop_mono (fun _ => Nat.le_self_pow hk.ne' _) scale.m_top
  have hb := top.eventually ha
  filter_upwards [hr,hb] with j hj hj'
  intro N _ _ _ hQ hinj q hq hq' X hX
  obtain ⟨accept,hw,_,hrecv⟩ := hj
  obtain ⟨arch,ht,harch⟩ := hj' (Q j) (label j) hQ hinj hq'
  exact ⟨accept,arch,hw q hq,ht,fun w x hx => (harch w x hx).trans hX,hrecv⟩

#print axioms curvePowerTests
end Q484.JointCrystal
