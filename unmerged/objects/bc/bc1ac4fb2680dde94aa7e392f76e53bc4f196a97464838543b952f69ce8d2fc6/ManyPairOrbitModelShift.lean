import Q484.JointCrystal.ManyPairJetOrbitsShift
import Q484.SingleCrystal.StreamDirectionPower
namespace Q484.JointCrystal
open Q484.CompareFull Q484.CrystalFull Q484.Readout Q484.HeightGrid Q484.Crystal Q484.Criterion Q484.Signed Q484.Height MvPolynomial
open Q484.Smooth Q484.General Q484.Scales Q484.Stopping Q484.Upper Q484.Compression Module Filter
open scoped Classical NumberField
set_option maxHeartbeats 4500000
set_option maxRecDepth 8192

theorem manyPairOrbitModelShift {S I J : Type} [Fintype S] [DecidableEq S] [Nonempty S]
    {r b d l : ℕ} (h : Fin d ≃ Letter S) {e : Words S r} {v : Words S r → ℂ}
    {G : Set (Words S r → ℤ)} {j q : ℕ → ℕ} {pool : ℕ → Finset ℕ}
    (hr : 0 < r) (hb : 100*(d^(2*r))*(2*r) ≤ b) (c : Words S r → ℚ) (E b₀ : ℕ) (hE : 5*b₀+1 ≤ E)
    (hs : ∀ᶠ t in atTop, DenseSelectedAt e v G (2*r) l b (d^(2*r)) t (j t) (q t) (pool t))
    (hp : ∀ᶠ t in atTop, pool t = Q484.Main.primeWindowSet (window b t (j t)))
    (p : MvPolynomial (Empty ⊕ Slots S) ℚ) (U : Frame ℂ) (hf : U.det ≠ 0) (anchor : S → Fin 5 → ℕ) :
    ∀ᶠ t in atTop,
    let F := stageSystem v G (d^(2*r)) (level b (d^(2*r))) (cutoff b) t (j t)
    let m := Q484.Main.sampledIndex F (pool t) (q t)
    let N := m^(2*r)
    ∀ {D : ℕ}, 1 ≤ D → ∀ (a : ManyNode S D), manyNodeNat a = anchor →
    equationSpace ℂ F ⊓ LinearMap.ker (rationalFunctional ℂ c) < equationSpace ℂ F →
    ∀ y : ManyNode S D → Words S r → ℂ, (∀ i, y i ∈ equationSpace ℂ F) →
    (∀ i, rationalFunctional ℂ c (y i) = 0) →
    (∀ i, ‖manyPhysicalJet r U (manyGridValue p) a i - y i‖ ≤ ((2:ℝ)^(m^4))⁻¹) →
    ∀ [∀ l : ↥(pool t), Fact l.val.Prime] [NeZero N] (hq : q t ∣ N)
        (hl : ∀ l : ↥(pool t), l.val ∣ N)
        (W : ∀ l : ↥(pool t), Submodule (ZMod l.val) (Words S r → ZMod l.val))
        (hc : ∀ l : ↥(pool t), IsCompl (reducedEquationLattice l.val F) (W l))
        (z : ∀ l : ↥(pool t), W l →ₗ[ZMod l.val] reducedEquationLattice l.val F)
        {K Base : Type} [Field K] [NumberField K] [Field Base] [NumberField Base]
        [Algebra Base K] [IsScalarTower ℚ Base K] [FiniteDimensional Base K] [IsGalois Base K]
        [Algebra Base ℂ] (τ : K →ₐ[ℚ] ℂ) (hτ : ∀ a : Base, τ (algebraMap Base K a) = algebraMap Base ℂ a)
        (φ : K →ₐ[Base] ℂ)
        (σ : (K ≃ₐ[Base] K) → CoordinateAut (Words S r) N) (enum : Fin (d^(2*r)) ≃ Words S r),
        let S₀ := samplingSubgroup e (pool t) hq hl (fun l => pulledGraph (hc l) (z l))
        ∃ g : K ≃ₐ[Base] K, (Q484.Quant.orbitEmbedding τ g).toRingHom = φ.toRingHom ∧
        ∀ {L : ℕ} (lift : S × Fin 5 ↪ MarkParam I J) (hL : L ≤ D+1) (x : MarkParam I J → Fin L),
        L ≤ m^b₀ →
        let ψ := (Q484.Quant.orbitEmbedding τ g).toRingHom
        let i := streamDirectionSmallNode lift hL x
        let Sg := S₀.map (σ g).toAddEquiv.toAddMonoidHom
        let B := fun _ : Fin (2*r) => manyBoxBasis h U (fun s => U * manyNodeMatrix ℂ i s)
        let w := fun g => ψ (eval (fun j => gridNode K (x j)) ((streamDirectionGrid h lift r p a K).coeff g))
        (∀ g, ‖w g‖ ≤ (m:ℝ)^E) →
        ∃ (n : ℕ) (A : Matrix (Words S r) (Fin n) ℤ) (enum' : Fin (d^(2*r)) ≃ Words S r)
          (R : Matrix (Fin n) (Words S r) ℤ) (Z : Fin (2*r) → Matrix (Fin d) (Fin d) ℂ) (u : Fin n → ℂ),
          0 < n ∧ n ≤ d^(2*r) ∧ R * A = 1 ∧
          (∀ g, ‖w g‖ ≤ (m:ℝ)^E) ∧ (∀ t, Z t * B t = 1) ∧ (∀ t i j, ‖B t i j‖ ≤ (m:ℝ)^E) ∧
          (∀ t i j, ‖Z t i j‖ ≤ (m:ℝ)^E) ∧ (∀ l, ‖u l‖ ≤ (2:ℝ)^(m^2)) ∧
          (∀ g, ‖globalFullTransform B w g - ∑ l, (A (Equiv.arrowCongr (Equiv.refl (Fin (2*r))) h g) l : ℂ)*u l‖ ≤
            ((2:ℝ)^(m^4))⁻¹) ∧
          Sg.index = m ∧
          (Q484.Scales.degree b t (j t) : ℝ)^((1:ℝ)/2 + 2*(1/(b:ℝ))*(2*r:ℕ)*n) *
            (∏ i, ‖fun j => A (enum' j) i‖) ≤ ((Sg ⊔ (ColumnMap N A).range).index : ℝ) := by
  have hd : 0 < d := (Nat.zero_le _).trans_lt (h.symm (none,0,0)).isLt
  have scale := curveBoxScales (lt_of_lt_of_le (by positivity) hb) hs
  filter_upwards [manyPairJetOrbitsShift h hr hb c E hs hp p U hf anchor,
    scale.m_top.eventually (streamDirectionPower (I:=I) (J:=J) h U hf b₀),
    scale.m_top.eventually (eventually_ge_atTop 1)] with t jet power hm
  intro F m N D hD a ha lt y hy hz near
  obtain ⟨n,hn,hn',A,R,hR,orbit⟩ := jet hD a ha lt y hy hz near
  intro _ _ hq hl W hc z K Base _ _ _ _ _ _ _ _ _ τ hτ φ σ enum S₀
  obtain ⟨g,hg,hi,hprod,approx⟩ := orbit hq hl W hc z τ hτ φ σ enum
  refine ⟨g,hg,?_⟩
  rw [hg]
  intro L lift hL x hx ψ i Sg B w hw
  obtain ⟨Z,hZ,hB,hZ'⟩ := power lift hL x hx
  have hpow : (m:ℝ)^(5*b₀+1) ≤ (m:ℝ)^E := pow_le_pow_right₀ (by exact_mod_cast (show 1 ≤ m from hm)) hE
  have hB' : ∀ t i j, ‖B t i j‖ ≤ (m:ℝ)^E := fun _ i j => (hB i j).trans hpow
  obtain ⟨u,hu,happrox⟩ := approx lift hL x hB' hw
  exact ⟨n,A,enum,R,fun _ => Z,u,hn,hn',hR,hw,fun _ => hZ,hB',fun _ i j => (hZ' i j).trans hpow,
    hu,happrox,hi,hprod⟩
#print axioms manyPairOrbitModelShift
end Q484.JointCrystal
