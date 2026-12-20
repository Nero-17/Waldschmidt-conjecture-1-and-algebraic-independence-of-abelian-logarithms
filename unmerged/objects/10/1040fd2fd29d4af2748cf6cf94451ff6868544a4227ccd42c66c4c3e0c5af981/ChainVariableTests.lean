import Q484.SingleCrystal.ChainPowerTests
import Q484.Local.ReceivingAcceptance
import Q484.PositiveSection.LetterGoodArchPower
open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain Filter Finset
open Q484.Geometry Q484.Division Q484.Readout Q484.Main
open scoped CategoryTheory.MonObj Classical Fin.CommRing

namespace Q484.JointCrystal
open Q484.Local Q484.PositiveSection Q484.Scales Q484.Projection.ProjectiveChart
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

theorem curveVariableTests {K Ω L : Type} [Field K] [NumberField K] [Field Ω] [Algebra K Ω]
    [NontriviallyNormedField L] [Algebra K L] [IsAlgClosed L] [IsUltrametricDist L]
    {A : AbelianVariety K} (E : VectorExtension A) {n : ℕ}
    (e : (Fin n → L) → E.ambientPoints L) {M : Type} [Fintype M] [Nonempty M] (v : M → Fin n → L)
    {base : fieldSource K ⟶ E.total} {J : Type} [Fintype J]
    (C : RegularChart E.total base J) (B : ℝ)
    {k : ℕ} {m : ℕ → ℕ} {D : ℕ → IntermediateField K Ω}
    {Q : ∀ r, M → fieldRows E.total (D r)}
    {label : ∀ r, (Fin n → ZMod (m r ^ k)) →+ fieldRows E.total (D r)}
    (p : ℕ) [Fact p.Prime] (hn : ‖(p : L)‖ = (p : ℝ)⁻¹)
    (place : Ideal (𝓞 K)) [place.IsMaximal] [place.LiesOver (Ideal.span {(p : ℤ)})]
    (heq : place = markedPlace (algebraMap K L))
    (rows : ∀ a, receivingRows E e (v a) C.U C.coord B k m D (fun j => Q j a) label)
    {Idx : Type} [Fintype Idx] {degree : ℕ → ℕ} (scale : PaperScale m degree) (hk : 0 < k) (hn' : 0 < n)
    (P : M → E.points) (c : E.parameters (Fin n)) (hc : E.goodParameters c)
    (bost : ∀ σ : K →+* ℂ, letI := σ.toAlgebra; bostPeriods E) (f : A.variety.left ⟶ space Idx K) (i : Idx)
    (hi : f ⁻¹ᵁ U K i ≠ ⊥) (hC : (E.projection.left ≫ f) ⁻¹ᵁ U K i ≤ C.U)
    :
    ∃ (c₀ e₀ r : ℕ) (ε : ℝ), 0 < ε ∧ B ≤ (p:ℝ)^e₀ ∧ ∀ᶠ j : ℕ in atTop,
      let N := m j ^ k
      ∀ [NeZero N] [NumberField (D j)] [FiniteDimensional K (D j)],
      (∀ a, N • Q j a = restrictPoints E.total (fieldPointArrow K (D j)) (P a)) → Function.Injective (label j) →
      ∀ {q : ℕ}, (n+1)*(2*c₀)*q ≤ N^2 → q*(n+1) ≤ ⌊(N:ℝ)^ε⌋₊ →
      ∀ X : ℝ, (N:ℝ)^r ≤ 2*Real.exp X →
      ∀ a, ∃ (accept : ↥(receivingPlaces (D j) place) → FullGrid (Fin n) N → Prop)
        (arch : InfinitePlace (D j) → FullGrid (Fin n) N → Prop),
        (∀ w x, (univ.filter fun a : Option (Fin n) → Fin n → ZMod N =>
            ¬ accept w (x + gridTorsionEmbed (Fin n) N a)).card * q ≤
            Fintype.card (Option (Fin n) → Fin n → ZMod N)) ∧
        (∀ w x, (univ.filter fun a : Option (Fin n) → Fin n → ZMod N =>
            ¬ arch w (x + gridTorsionEmbed (Fin n) N a)).card * q ≤
            Fintype.card (Option (Fin n) → Fin n → ZMod N)) ∧
        (∀ w x, arch w x → rowHeight C (Q j a) (label j) x w.embedding ≤ 2*Real.exp X) ∧
        ∀ w x, accept w x → ∀ (hx : chartKeep C (Q j a) (label j) x) u t,
        ‖algebraMap (D j) (receiveField (D j) p place ((receivingIndex (D j) place).symm w))
          (sectionValue C.U (C.coord t) (gridBlock (Q j a) (label j) x u).toMul.left (hx u))‖ ≤
            (p : ℝ)^e₀ := by
  choose C₀ E₀ R₀ ε hε hB run using fun a =>
    curvePowerTests E e (v a) C B p hn place heq (rows a) scale hk hn' (P a) c hc bost f i hi hC
  obtain ⟨u,_,hu⟩ := exists_min_image univ ε univ_nonempty
  have hsum (g : M → ℕ) (a : M) : g a ≤ ∑ j, g j :=
    single_le_sum (f := g) (fun _ _ => Nat.zero_le _) (mem_univ a)
  have hp : (1:ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hpow (a : M) : (p:ℝ)^E₀ a ≤ (p:ℝ)^(∑ j, E₀ j) := pow_le_pow_right₀ hp (hsum _ _)
  refine ⟨∑ j, C₀ j,∑ j, E₀ j,∑ j, R₀ j,ε u,hε u,(hB u).trans (hpow u),?_⟩
  filter_upwards [Filter.eventually_all.mpr run] with j hj
  intro N _ _ _ hQ hinj q hq hq' X hX a
  have hN : (1:ℝ) ≤ N := by exact_mod_cast NeZero.pos N
  have h₁ : (n+1)*(2*C₀ a)*q ≤ N^2 := (Nat.mul_le_mul_right _
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (hsum C₀ a)))).trans hq
  have h₂ : q*(n+1) ≤ ⌊(N:ℝ)^ε a⌋₊ :=
    hq'.trans (Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hN (hu a (mem_univ a))))
  obtain ⟨acc,arch,ha,hb,hh,hr⟩ := hj a (hQ a) hinj h₁ h₂ X
    ((pow_le_pow_right₀ hN (hsum R₀ a)).trans hX)
  exact ⟨acc,arch,ha,hb,hh,fun w x hx h t l => (hr w x hx h t l).trans (hpow a)⟩

#print axioms curveVariableTests
end Q484.JointCrystal
