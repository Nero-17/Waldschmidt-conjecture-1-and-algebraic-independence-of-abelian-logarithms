import U3SameLevelRelabel
import U10TensorGridHeight
import Q484.MixedFull.CharacterFrequency
import Q484.MixedFull.StdRoot
import Q484.Mixed.OrientedRoot
import Q484.QuantFull.MovingFieldBound

open CategoryTheory AlgebraicGeometry Filter Topology
open scoped CategoryTheory.MonObj Classical
namespace Q484.OneEquation
open Q484.Geometry Q484.Readout Q484.TangentBase Q484.Spread Q484.Division Q484.Main
open Matrix Q484.U3Common Q484.Scales Q484.MovingCompare
noncomputable section
set_option maxHeartbeats 2100000
set_option maxRecDepth 4096

section
variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω]
  [Algebra Ω ℂ] (L : IntermediateField K Ω) {N : ℕ} [NeZero N]

private theorem levelRoot (h : ∀ z : Ω, z ^ N = 1 → z ∈ L)
    (τ : L →+* ℂ) (ext : ∀ z : L, algebraMap Ω ℂ (algebraMap L Ω z) = τ z) :
    ∃ ζ : L, τ ζ = ZMod.stdAddChar (1 : ZMod N) ∧ ζ ^ N = 1 := by
  have units : ∀ t : Ωˣ, t ^ N = 1 → ∃ u : Lˣ,
      Units.map (algebraMap L Ω).toMonoidHom u = t := by
    intro t ht
    have ht' : (t : Ω)^N = 1 := by
      simpa using congrArg (fun x : Ωˣ => (x : Ω)) ht
    let a : L := ⟨t,h t ht'⟩
    have ha : a ≠ 0 := fun e => t.ne_zero (congrArg (fun b : L => (b : Ω)) e)
    exact ⟨Units.mk0 a ha,Units.ext rfl⟩
  obtain ⟨ζ,hζ,hr⟩ := Q484.Mixed.stdRoot units
  exact ⟨ζ,(ext ζ).symm.trans hζ,hr⟩
end

def SameLevelCharacters {L : Type} [Field L] (N k d : ℕ) [NeZero N]
    (β : Type) (τ : L →+* ℂ) : Prop :=
  let G := Multiplicative (Fin d → ZMod N)
  let q : Fin k × β → G → Fin d → ZMod N := Q484.Mixed.divisionQ
  ∃ ζ : L, τ ζ = ZMod.stdAddChar (1 : ZMod N) ∧ ζ ^ N = 1 ∧
    ∃ χ : Fin k × β → G → G →* Lˣ,
      (∀ r, Function.Bijective (q r)) ∧ (∀ r, Function.Injective (χ r)) ∧
      (∀ r a b, q r (a*b) = q r a + q r b) ∧
      (∀ r a b, χ r (a*b) = χ r a * χ r b) ∧
      ∀ r a y, (χ r a y : L) = ζ ^ (dotProduct (q r a) y.toAdd).val

private theorem sameLevelCharacters_of_root {L : Type} [Field L] (N k d : ℕ) [NeZero N]
    (β : Type) (τ : L →+* ℂ) (ζ : L)
    (hζ : τ ζ = ZMod.stdAddChar (1 : ZMod N)) (hr : ζ ^ N = 1) :
    SameLevelCharacters N k d β τ := by
  obtain ⟨χ,inj,mul,val⟩ := Q484.Mixed.divisionCharacter d τ ζ hζ hr
  exact ⟨ζ,hζ,hr,fun _ => χ,Q484.Mixed.divisionQ_bijective,fun _ => inj,
    Q484.Mixed.divisionQ_mul,fun _ => mul,fun _ => val⟩

variable {K : Type} [Field K] [NumberField K] {A : AbelianVariety K}
    (E : VectorExtension A) {n : ℕ}

variable (Ω : Type) [Field Ω] [Algebra K Ω] [CharZero Ω] [IsAlgClosure K Ω]
    [IsAlgClosed Ω] [IsGalois K Ω]

theorem u10SameLevelCharacterGrid
    (univ : (baseChangeExtension Ω E).universal)
    (bost : ∀ σ : K →+* ℂ, letI := σ.toAlgebra;
             (baseChangeExtension Ω E).universal → bostPeriods E)
    (flat : A.MilneFiniteFlat) (model : milneGoodModel A)
    (norm : milneNormalization Ω A)
    (c : E.parameters (Fin n)) (hc : E.goodParameters c) (x : E.points)
    {F : Type} [NontriviallyNormedField F] [CharZero F] [Algebra K F]
    (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] F] [CompleteSpace F]
    {J : Type} [Finite J] (W : J → Set (Fin n → F)) (hW : ∀ j, W j ∈ 𝓝 0)
    (himag : ∃ i : K, i^2 = -1) (σ : K →+* ℂ)
    {Vars : Type} [DecidableEq Vars] {k d : ℕ} (_hk : 2 ≤ k)
    (tensor : (Fin k → Fin d) → MvPolynomial Vars K) (h₀ : (Fin k → Fin d) → K)
    {M D : ℕ → ℕ} (scale : PaperScale M D) (cGrid : ℝ) :
    ∃ (imag : K) (c₀ A₁ deg : ℕ) (log : E.points →+ (Fin n → F))
      (s : ℕ) (S : Finset ℕ) (per : Q484.U3Common.Family E (s • x) n),
      imag^2 = -1 ∧ σ imag = Complex.I ∧ 0 < c₀ ∧
      E.normalizedLog p c log ∧ 0 < s ∧ (∀ j, log (s • x) ∈ W j) ∧
      log x = (s : F)⁻¹ • log (s • x) ∧ (∀ q ∈ S, Nat.Prime q) ∧
      ∀ᶠ r in atTop,
        let m := M r
        let N := m^k
        let size := ⌊(m:ℝ)*(D r:ℝ)^(2*exponent d k)*smoothR m^cGrid⌋₊ + 1
        ∃ hN : 0 < N, letI : NeZero N := ⟨hN.ne'⟩;
        ∃ L : IntermediateField K Ω, ∃ _nf : NumberField L,
        FiniteDimensional K L ∧ IsGalois K L ∧
        Module.finrank K L ≤ N ^ (n ^ 2 + n + 1) ∧
        unramifiedOutside K L (S ∪ N.primeFactors) ∧
        (Module.finrank ℚ L : ℝ) + Q484.Division.rootDiscr L ≤
          divisionBoundConstant K S * (N : ℝ) ^ (n ^ 2 + n + 1 + 1) ∧
        (∀ z : Ω, z ^ N = 1 → z ∈ L) ∧
        (∀ τ : K →+* ℂ, letI := τ.toAlgebra; Compatible E Ω (s • x) (per τ) N L) ∧
        (∀ (Q P : fieldRows E.total L) (a b : (Fin n → ZMod N) →+ fieldRows E.total L),
          N • towerPoints K L Ω E.total Q = restrictPoints E.total (fieldPointArrow K Ω) (s • x) →
          N • towerPoints K L Ω E.total P = restrictPoints E.total (fieldPointArrow K Ω) (s • x) →
          Function.Bijective (gridPoint Q a) → Function.Bijective (gridPoint P b) →
          GridRelabel Q P a b) ∧
        (∀ e₁ : ℕ, k*(n^2+n+2)+1 ≤ e₁ →
          (Module.finrank ℚ L : ℝ) + Q484.Division.rootDiscr L ≤ (M r:ℝ)^e₁) ∧
        (∃ σ₀ : L →ₐ[ℚ] ℂ, (∀ t : K, σ₀ (algebraMap K L t) = σ t) ∧
          σ₀ (algebraMap K L imag) = Complex.I ∧
          SameLevelCharacters N k d (Fin ⌈X m^3⌉₊) σ₀.toRingHom) ∧
        (m:ℝ)*(D r:ℝ)^(2*exponent d k)*smoothR m^cGrid < size ∧
        Function.Injective (fun j : Fin size => (j.val : ℤ)) ∧
        ∀ {SiteIdx : Type} (places : Finset SiteIdx),
          let grid := fun (_ : SiteIdx) (_ : Vars) (j : Fin size) => (j.val : ℤ)
          let tens := fun j => MvPolynomial.map (algebraMap K L) (tensor j)
          let h₁ := fun v (i : Vars → Fin size) j =>
            MvPolynomial.eval (fun a => (grid v a (i a) : L)) (tens j)
          let b := (m:ℝ)^A₁
          1 ≤ b ∧ (∀ Amax : ℝ, (A₁:ℝ) ≤ Amax → b ≤ (m:ℝ)^Amax) ∧
          (∀ j, (tens j).totalDegree ≤ deg) ∧
          (∀ j, (c₀:L)*algebraMap K L (h₀ j) ∈ (integralClosure ℤ L).toSubring) ∧
          (∀ ψ : L →+* ℂ, ∀ j, ‖ψ (algebraMap K L (h₀ j))‖ ≤ b) ∧
          (∀ v ∈ places, ∀ i j, (c₀:L)*h₁ v i j ∈ (integralClosure ℤ L).toSubring) ∧
          (∀ v ∈ places, ∀ i (ψ : L →+* ℂ) j, ‖ψ (h₁ v i j)‖ ≤ b) ∧
          ∀ v ∈ places, ∀ a i, (grid v a i).natAbs ≤ m^3 := by
  obtain ⟨imag,hi,hσ⟩ := Q484.Mixed.oriented_root σ himag
  obtain ⟨c₀,A₁,deg,hc₀,grids⟩ := u10IntegerSitesHeight scale cGrid tensor h₀
  obtain ⟨log,s,S,per,hn,hs,hw,hback,hS,levels⟩ :=
    u3SameLevelRelabel E Ω univ bost flat model norm c hc x p W hW
  refine ⟨imag,c₀,A₁,deg,log,s,S,per,hi,hσ,hc₀,hn,hs,hw,hback,hS,?_⟩
  filter_upwards [grids,scale.m_top.eventually (eventually_ge_atTop 2),
    Q484.QuantTheta.movingFieldBound K S k (n^2+n+1) scale.m_top] with r gridAt hm fieldAt
  intro m N size
  have hm' : 1 ≤ m := le_trans (by decide : 1 ≤ 2) hm
  have hmR : (1:ℝ) ≤ m := by exact_mod_cast hm'
  have hN : 0 < N := pow_pos (show 0 < m from hm') k
  refine ⟨hN,?_⟩
  letI : NeZero N := ⟨hN.ne'⟩
  obtain ⟨L,nf,fin,gal,degree,ram,disc,roots,compat,relabel⟩ := levels N hN
  obtain ⟨hsz,hinj,hgrid⟩ := gridAt
  refine ⟨L,nf,fin,gal,degree,ram,disc,roots,compat,relabel,?_,?_,hsz,hinj,?_⟩
  · intro e₁ he₁
    exact (fieldAt L disc).trans (pow_le_pow_right₀ hmR he₁)
  · letI : Algebra K ℂ := σ.toAlgebra
    let τ : L →ₐ[K] ℂ := IsAlgClosed.lift
    obtain ⟨al,tw,ext,_⟩ := compat σ τ
    let σ₀ : L →ₐ[ℚ] ℂ := τ.toRingHom.toRatAlgHom
    have hbase (t : K) : σ₀ (algebraMap K L t) = σ t := τ.commutes t
    obtain ⟨ζ,hζ,hr⟩ := levelRoot L roots σ₀.toRingHom ext
    exact ⟨σ₀,hbase,(hbase imag).trans hσ,
      sameLevelCharacters_of_root N k d _ σ₀.toRingHom ζ hζ hr⟩
  · intro SiteIdx places grid tens h₁ b
    obtain ⟨hb,hd,hd₀,ha₀,hd₁,ha₁,hsmall⟩ := hgrid L places
    refine ⟨hb,?_,hd,hd₀,ha₀,hd₁,ha₁,hsmall⟩
    intro Amax hA
    exact (Real.rpow_natCast (m:ℝ) A₁).symm.le.trans
      (Real.rpow_le_rpow_of_exponent_le hmR hA)

#print axioms u10SameLevelCharacterGrid
end
end Q484.OneEquation
