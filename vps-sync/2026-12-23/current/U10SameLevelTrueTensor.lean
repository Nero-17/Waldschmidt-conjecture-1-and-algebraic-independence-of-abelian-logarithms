import U10SameLevelWeightedRows
import Q484.OneEquation.GroundReceiver
import Q484.ReceivingFull.ClosurePlaces
import Q484.General.PolynomialH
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
open Q484.Signed MvPolynomial
variable {K F : Type} [Field K] [NumberField K] [NontriviallyNormedField F]
    [CharZero F] [Algebra K F] [IsScalarTower ℚ K F] [CompleteSpace F]
    [IsAlgClosed F] [IsUltrametricDist F]
    (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] F]
    (L : Type) [Field L] [NumberField L] [Algebra K L]
    (v₀ : Ideal (𝓞 K)) [v₀.IsMaximal] [v₀.LiesOver (Ideal.span {(p : ℤ)})]
    {Vars : Type} (Γp : Vars → F)
    (mem : ∀ i, Γp i ∈ closure (Set.range (IsScalarTower.toAlgHom ℚ K F)))
    (k : ℕ) {d : ℕ} (matrix : Matrix (Fin d) (Fin d) (MvPolynomial Vars K))
    (e : Fin d → K) (f : MvPolynomial Vars K) (a : Vars → K)

def U10TrueTensorAt : Prop :=
  let Kv := receiveField L p v₀
  let embed := fun v => algebraMap L (Kv v)
  ∃ ρ : ∀ v, ↥(cmBaseClosure p (IsScalarTower.toAlgHom ℚ K F)) →+* Kv v,
    (∀ v, Isometry (ρ v)) ∧
    (∀ v z, ρ v (groundMap p (IsScalarTower.toAlgHom ℚ K F) z) =
      embed v (algebraMap K L z)) ∧
    let point := fun v i => ρ v ⟨Γp i,mem i⟩
    ∃ (τ : ↥(primesOverFinset v₀ (𝓞 L)) → L →ₐ[K] F) (lift : ∀ v, Kv v →+* F),
      (∀ v, Isometry (lift v)) ∧
      (∀ v z, lift v (embed v z) = τ v z) ∧
      (∀ v, lift v ∘ point v = Γp) ∧
      (∀ v z, lift v (ρ v z) = z.val) ∧
      (∀ v y, ‖lift v y‖ = ‖y‖) ∧
      (∀ v i, ‖point v i‖ = ‖Γp i‖) ∧
      (∀ v (P : MvPolynomial Vars L), lift v (eval (point v) (MvPolynomial.map (embed v) P)) =
        eval₂Hom (τ v).toRingHom Γp P) ∧
      (∀ v (P : MvPolynomial Vars L), ‖eval (point v) (MvPolynomial.map (embed v) P)‖ =
        ‖eval₂Hom (τ v).toRingHom Γp P‖) ∧
      (∀ v (P : MvPolynomial Vars K), lift v (eval (point v)
        (MvPolynomial.map (embed v) (MvPolynomial.map (algebraMap K L) P))) =
          eval₂Hom (algebraMap K F) Γp P) ∧
      ∀ v j, eval (point v) (MvPolynomial.map (embed v) (MvPolynomial.map (algebraMap K L)
        (Q484.General.polynomialH k matrix e f a j))) =
          embed v (algebraMap K L (pureCoordinates k e j))

theorem u10TrueAt [FiniteDimensional K L]
    (hw : ∀ z ∈ v₀, ‖algebraMap K F (z : K)‖ < 1)
    (hdet : (matrix.map (eval₂Hom (algebraMap K F) Γp)).det = 1)
    (zero : eval₂Hom (algebraMap K F) Γp f = 0) :
    U10TrueTensorAt p L v₀ Γp mem k matrix e f a := by
  unfold U10TrueTensorAt
  intro Kv embed
  obtain ⟨ρ,iso,base⟩ := ground_receivers p (IsScalarTower.toAlgHom ℚ K F) v₀ hw L
  refine ⟨ρ,iso,base,?_⟩
  intro point
  obtain ⟨τ,lift,hi,hl,hpoint,hback⟩ :=
    Q484.ReceivingFull.closure_places p L v₀ hw Γp mem ρ iso base
  have hn : ∀ v y, ‖lift v y‖ = ‖y‖ :=
    fun v y => (hi v).norm_map_of_map_zero (map_zero _) y
  have heval : ∀ v (P : MvPolynomial Vars L),
      lift v (eval (point v) (MvPolynomial.map (embed v) P)) =
        eval₂Hom (τ v).toRingHom Γp P := by
    intro v P
    have hc : (lift v).comp (embed v) = (τ v).toRingHom := RingHom.ext (hl v)
    have hp : (fun i => lift v (point v i)) = Γp := hpoint v
    rw [MvPolynomial.eval_map (embed v) (point v) P]
    change lift v (eval₂Hom (embed v) (point v) P) = _
    rw [MvPolynomial.map_eval₂Hom (embed v) (point v) (lift v) P,hc,hp]
  have hK : ∀ v (P : MvPolynomial Vars K), lift v (eval (point v)
      (MvPolynomial.map (embed v) (MvPolynomial.map (algebraMap K L) P))) =
        eval₂Hom (algebraMap K F) Γp P := by
    intro v P
    have hc : (τ v).toRingHom.comp (algebraMap K L) = algebraMap K F :=
      RingHom.ext (τ v).commutes
    rw [heval,eval₂Hom_map_hom,hc]
  refine ⟨τ,lift,hi,hl,hpoint,hback,hn,?_,heval,?_,hK,?_⟩
  · intro v i
    have hp : lift v (point v i) = Γp i := congrFun (hpoint v) i
    rw [← hn v (point v i),hp]
  · intro v P
    exact (hn v _).symm.trans (congrArg norm (heval v P))
  · intro v j
    apply (lift v).injective
    rw [hK,hl,(τ v).commutes]
    have ht := congrFun (Q484.General.polynomialH_true k matrix e f a
      (algebraMap K F) Γp hdet zero) j
    exact ht.trans (by simp only [pureCoordinates, Function.comp_apply, map_prod])
end

variable {K : Type} [Field K] [NumberField K] {A : AbelianVariety K}
    (E : VectorExtension A) {n : ℕ}
variable (Ω : Type) [Field Ω] [Algebra K Ω] [CharZero Ω] [IsAlgClosure K Ω]
    [IsAlgClosed Ω] [IsGalois K Ω]
theorem u10SameLevelTrueTensor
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
    [IsUltrametricDist F] [IsAlgClosed F] [IsScalarTower ℚ K F]
    (matrix : Matrix (Fin d) (Fin d) (MvPolynomial Vars K))
    (e : Fin d → K) (f : MvPolynomial Vars K) (a : Vars → K) (Γp : Vars → F)
    (mem : ∀ i, Γp i ∈ closure (Set.range (IsScalarTower.toAlgHom ℚ K F)))
    (hdet : (matrix.map (MvPolynomial.eval₂Hom (algebraMap K F) Γp)).det = 1)
    (zero : MvPolynomial.eval₂Hom (algebraMap K F) Γp f = 0)
    {M D : ℕ → ℕ} (scale : PaperScale M D) (cGrid : ℝ)
    (hd : 0 < d) (ηWeight : ℝ) (hη : 0 < ηWeight) :
    let φ := algebraMap K F
    let hφ : ‖φ (p:K)‖ = (p:ℝ)⁻¹ := by
      rw [map_natCast, ← map_natCast (algebraMap ℚ_[p] F) p,norm_algebraMap',Padic.norm_p]
    let tensor := Q484.General.polynomialH k matrix e f a
    let h₀ := pureCoordinates k e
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
        U10TrueTensorAt p L v₀ Γp mem k matrix e f a ∧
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
  intro φ hφ tensor h₀
  obtain ⟨imag,c₀,A₁,deg,log,s,S,per,hi,hσ,hc₀,hn,hs,hw,hback,hS,levels⟩ :=
    u10SameLevelWeightedRows E Ω univ bost flat model norm c hc x p W hW himag σ
      _hk tensor h₀ scale cGrid hd ηWeight hη φ hφ
  refine ⟨imag,c₀,A₁,deg,log,s,S,per,hi,hσ,hc₀,hn,hs,hw,hback,hS,?_⟩
  filter_upwards [levels] with r level
  intro m N size
  obtain ⟨hN,level'⟩ := level
  refine ⟨hN,?_⟩
  letI : NeZero N := ⟨hN.ne'⟩
  obtain ⟨L,nf,fin,gal,degree,ram,disc,roots,compat,relabel,field,
    rest⟩ := level'
  refine ⟨L,nf,fin,gal,degree,ram,disc,roots,compat,relabel,field,?_⟩
  intro v₀ places
  letI : v₀.IsMaximal := markedPlace_isMaximal φ (Fact.out : p.Prime)
    (by simpa only [map_natCast] using hφ)
  letI : v₀.LiesOver (Ideal.span {(p : ℤ)}) :=
    markedPlace_liesOver φ (Fact.out : p.Prime) (by simpa only [map_natCast] using hφ)
  have hplace : ∀ z ∈ v₀, ‖algebraMap K F (z : K)‖ < 1 := fun _ hz => hz
  exact ⟨u10TrueAt p L v₀ Γp mem k matrix e f a hplace hdet zero,rest⟩

#print axioms u10TrueAt
#print axioms u10SameLevelTrueTensor
end
end Q484.OneEquation
