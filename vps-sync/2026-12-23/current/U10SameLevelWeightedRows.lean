import U10SameLevelCharacterGrid
import Q484.CompareFull.ReceivePlaces
import Q484.CompareFull.ReceiveWeight
import Q484.Division.IntegralNorm

open CategoryTheory AlgebraicGeometry Filter Topology
open scoped CategoryTheory.MonObj Classical NumberField
namespace Q484.OneEquation
open Q484.Geometry Q484.Readout Q484.TangentBase Q484.Spread Q484.Division Q484.Main
open Matrix Q484.U3Common Q484.Scales Q484.MovingCompare
open NumberField IsDedekindDomain Q484.CompareFull Q484.Criterion
noncomputable section
set_option maxHeartbeats 12000000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 1000000

section
variable {K : Type} [Field K] [NumberField K] (L : Type) [Field L] [NumberField L]
    [Algebra K L] (p : ℕ) [Fact p.Prime] (v₀ : Ideal (𝓞 K)) [v₀.IsMaximal]
    [v₀.LiesOver (Ideal.span {(p : ℤ)})]

def U10Receiving : Prop :=
  let places := primesOverFinset v₀ (𝓞 L)
  let Kv := receiveField L p v₀
  let embed := fun v => algebraMap L (Kv v)
  let prime := vPrime (F:=L) (NeZero.ne v₀)
  places.Nonempty ∧ (∀ v ∈ places, v.IsMaximal) ∧
    (∀ v ∈ places, v.LiesOver v₀) ∧
    (∀ v, DenseRange (embed v)) ∧
    (∀ v, IsUltrametricDist (Kv v)) ∧ (∀ v, CompleteSpace (Kv v)) ∧
    (∀ v, (prime v).asIdeal = v.val) ∧
    (∀ v x, ‖embed v x‖ ≤ 1 → (prime v).valuation L x ≤ 1) ∧
    (∀ v ∈ places, v ≠ ⊥) ∧ (∀ v ∈ places, v.LiesOver (Ideal.span {(p : ℤ)})) ∧
    (∀ v, ‖embed v (p : L)‖ = (p : ℝ)⁻¹) ∧
    (∀ v, ∀ z : 𝓞 L, ‖embed v (algebraMap (𝓞 L) L z)‖ ≤ 1) ∧
    (∀ v, ∀ z : 𝓞 L, z ∉ v.val → ‖embed v (algebraMap (𝓞 L) L z)‖ = 1) ∧
    1 / (Module.finrank ℚ K : ℝ) ≤ ∑ v ∈ places,
      (((Ideal.span {(p : ℤ)}).ramificationIdx' v *
        (Ideal.span {(p : ℤ)}).inertiaDeg' v : ℕ) : ℝ) / (Module.finrank ℚ L : ℝ)

theorem u10Receiving : U10Receiving L p v₀ := by
  obtain ⟨ne,maximal,nz,aboveP,weight⟩ := receivePlaces L p v₀
  refine ⟨ne,maximal,fun v hv => ((mem_primesOverFinset_iff (NeZero.ne v₀) (𝓞 L)).mp hv).2,
    receive_dense L p v₀,fun v => receive_ultrametric L p v₀ v,fun v => ?_,
    fun v => rfl,receive_compatible L p v₀,nz,aboveP,receive_norm L p v₀,
    fun v => Q484.Division.integral_norm_le_one (algebraMap L (receiveField L p v₀ v)),
    receive_unit L p v₀,weight⟩
  change CompleteSpace (receiveField L p v₀ v)
  infer_instance
end

variable {K : Type} [Field K] [NumberField K] {A : AbelianVariety K}
    (E : VectorExtension A) {n : ℕ}
variable (Ω : Type) [Field Ω] [Algebra K Ω] [CharZero Ω] [IsAlgClosure K Ω]
    [IsAlgClosed Ω] [IsGalois K Ω]

def U10PeriodRow [Algebra K ℂ] (R : E.points) (per : Periods E R n)
    (N : ℕ) (L : IntermediateField K Ω) (ρ : L →ₐ[ℚ] ℂ)
    (Q : fieldRows E.total L) (a : (Fin n → ZMod N) →+ fieldRows E.total L) : Prop :=
  N • towerPoints K L Ω E.total Q = restrictPoints E.total (fieldPointArrow K Ω) R ∧
  Function.Bijective (gridPoint Q a) ∧
  ∃ _al : Algebra Ω ℂ, ∃ _tw : IsScalarTower K Ω ℂ,
    (∀ z : L, algebraMap Ω ℂ (algebraMap L Ω z) = ρ z) ∧
    towerPoints K Ω ℂ E.total (towerPoints K L Ω E.total Q) =
      per.exp ((N : ℂ)⁻¹ • per.u) ∧
    ∀ v, towerPoints K Ω ℂ E.total (towerPoints K L Ω E.total (a v)) =
      periodValue (per.exp.comp per.e.toLinearMap.toAddMonoidHom) N v

private theorem u10Rows [Algebra K ℂ] (R : E.points) (per : Periods E R n)
    (N : ℕ) (L : IntermediateField K Ω) (compat : Compatible E Ω R per N L)
    (reps : Finset (L →ₐ[ℚ] ℂ))
    (base : ∀ ρ ∈ reps, ∀ x : K, ρ (algebraMap K L x) = algebraMap K ℂ x) :
    ∃ (Q : ↥reps → fieldRows E.total L)
      (a : ↥reps → (Fin n → ZMod N) →+ fieldRows E.total L),
      ∀ ρ : ↥reps, U10PeriodRow E Ω R per N L ρ.val (Q ρ) (a ρ) := by
  have one (ρ : ↥reps) : ∃ Q a, U10PeriodRow E Ω R per N L ρ.val Q a := by
    let τ : L →ₐ[K] ℂ := { ρ.val.toRingHom with commutes' := base ρ.val ρ.property }
    obtain ⟨al,tw,ext,Q,a,hQ,hq,ha,bij⟩ := compat τ
    exact ⟨Q,a,hQ,bij,al,tw,ext,hq,ha⟩
  choose Q a row using one
  exact ⟨Q,a,row⟩

theorem u10SameLevelWeightedRows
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
    {M D : ℕ → ℕ} (scale : PaperScale M D) (cGrid : ℝ)
    (hd : 0 < d) (ηWeight : ℝ) (hη : 0 < ηWeight)
    [IsUltrametricDist F] (φ : K →+* F) (hφ : ‖φ (p:K)‖ = (p:ℝ)⁻¹) :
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
        let v₀ := markedPlace φ
        letI : v₀.IsMaximal := markedPlace_isMaximal φ (Fact.out : p.Prime)
          (by simpa only [map_natCast] using hφ)
        letI : v₀.LiesOver (Ideal.span {(p:ℤ)}) := markedPlace_liesOver φ (Fact.out : p.Prime)
          (by simpa only [map_natCast] using hφ)
        let places := primesOverFinset v₀ (𝓞 L)
        U10Receiving L p v₀ ∧
        (D r:ℝ)^(-exponent d k) ≤ 1 / (Module.finrank ℚ K : ℝ) ∧
        (∃ σ₀ : L →ₐ[ℚ] ℂ, (∀ t : K, σ₀ (algebraMap K L t) = σ t) ∧
          σ₀ (algebraMap K L imag) = Complex.I ∧
          SameLevelCharacters N k d (Fin ⌈X m^3⌉₊) σ₀.toRingHom ∧
          letI : Algebra K ℂ := σ.toAlgebra
          ∃ reps : Finset (L →ₐ[ℚ] ℂ), σ₀ ∈ reps ∧
            (∀ ρ, ρ ∈ reps ↔ ∃ τ : L →ₐ[K] ℂ, τ.restrictScalars ℚ = ρ) ∧
            (∀ ρ ∈ reps, ∀ z : K, ρ (algebraMap K L z) = σ z) ∧
            (∀ v ∈ places, ∀ _i : Vars → Fin size, ∀ ρ ∈ reps, conjEmbedding ρ ∉ reps) ∧
            (∀ v ∈ places, ∀ _i : Vars → Fin size,
              smoothR m ^ (-ηWeight) * (Module.finrank ℚ L : ℝ) ≤ 2 * (reps.card : ℝ)) ∧
            ∃ (Q : ↥reps → fieldRows E.total L)
              (a : ↥reps → (Fin n → ZMod N) →+ fieldRows E.total L),
              (∀ ρ : ↥reps, U10PeriodRow E Ω (s • x) (per σ) N L ρ.val (Q ρ) (a ρ)) ∧
              ∀ ρ τ : ↥reps, GridRelabel (Q ρ) (Q τ) (a ρ) (a τ)) ∧
        (m:ℝ)*(D r:ℝ)^(2*exponent d k)*smoothR m^cGrid < size ∧
        Function.Injective (fun j : Fin size => (j.val : ℤ)) ∧
          let grid := fun (_ : Ideal (𝓞 L)) (_ : Vars) (j : Fin size) => (j.val : ℤ)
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
  obtain ⟨imag,c₀,A₁,deg,log,s,S,per,hi,hσ,hc₀,hn,hs,hw,hback,hS,levels⟩ :=
    u10SameLevelCharacterGrid E Ω univ bost flat model norm c hc x p W hW himag σ
      _hk tensor h₀ scale cGrid
  refine ⟨imag,c₀,A₁,deg,log,s,S,per,hi,hσ,hc₀,hn,hs,hw,hback,hS,?_⟩
  letI : Algebra K ℂ := σ.toAlgebra
  have he : 0 < exponent d k := by
    have hk : 0 < k := by omega
    unfold exponent
    positivity
  have topD : Tendsto (fun r => (D r : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp scale.D_top
  have hK : 0 < (Module.finrank ℚ K : ℝ) := Nat.cast_pos.mpr Module.finrank_pos
  filter_upwards [levels, receiveWeight K imag hi scale.m_top hη,
    ((tendsto_rpow_neg_atTop he).comp topD).eventually (gt_mem_nhds (one_div_pos.mpr hK))]
    with r level weight small
  change (D r:ℝ)^(-exponent d k) < 1 / (Module.finrank ℚ K : ℝ) at small
  intro m N size
  obtain ⟨hN,level'⟩ := level
  refine ⟨hN,?_⟩
  letI : NeZero N := ⟨hN.ne'⟩
  obtain ⟨L,nf,fin,gal,degree,ram,disc,roots,compat,relabel,field,
    ⟨σ₀,hbase,hI,chars⟩,sz,inj,grid⟩ := level'
  refine ⟨L,nf,fin,gal,degree,ram,disc,roots,compat,relabel,field,?_⟩
  intro v₀ places
  letI : v₀.IsMaximal := markedPlace_isMaximal φ (Fact.out : p.Prime)
    (by simpa only [map_natCast] using hφ)
  letI : v₀.LiesOver (Ideal.span {(p : ℤ)}) :=
    markedPlace_liesOver φ (Fact.out : p.Prime) (by simpa only [map_natCast] using hφ)
  refine ⟨u10Receiving L p v₀,small.le,?_,sz,inj,grid places⟩
  obtain ⟨reps,mem,base,sep,card⟩ := weight L
  let τ₀ : L →ₐ[K] ℂ := { σ₀.toRingHom with commutes' := hbase }
  have hmem : σ₀ ∈ reps := (mem σ₀).mpr ⟨τ₀, by apply AlgHom.ext; intro z; rfl⟩
  obtain ⟨Q,a,row⟩ := u10Rows E Ω (s • x) (per σ) N L (compat σ) reps base
  refine ⟨σ₀,hbase,hI,chars,reps,hmem,mem,base,fun _ _ _ => sep,fun _ _ _ => card,
    Q,a,row,?_⟩
  intro ρ τ
  exact relabel _ _ _ _ (row ρ).1 (row τ).1 (row ρ).2.1 (row τ).2.1

#print axioms u10Receiving
#print axioms u10SameLevelWeightedRows
end
end Q484.OneEquation
