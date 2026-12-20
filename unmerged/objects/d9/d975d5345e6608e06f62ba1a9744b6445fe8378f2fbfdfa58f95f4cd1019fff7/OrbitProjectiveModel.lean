import Q484.HeightFull.OrbitBaseJetAt
import Q484.HeightFull.OrbitPureCorrection
import Q484.Local.EnvelopeIdeal
namespace Q484.Height
open Q484.Mixed
open Q484.CompareFull Q484.Arch Q484.TraceNext Q484.Quant Q484.TraceFull Q484.HeightGrid Q484.Upper
open Q484.Criterion Q484.Tensor Q484.Spectral Q484.Smooth Q484.Readout Real
open Q484.Scales Q484.Corners Q484.Compression Q484.General Q484.MovingCompare
open scoped Classical
set_option maxHeartbeats 6000000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 16384
set_option backward.isDefEq.respectTransparency false
variable {F : Type} [Field F]
variable {k d m : ℕ} [NeZero (m^k)]
local notation "G" => Multiplicative (Fin d → ZMod (m^k))
local notation "Copies" => Fin ⌈(X m)^3⌉₊
local notation "R₀" => (Fin k × Copies)
local notation "A₀" => (JetIndex d (jetOrder m) × G)
local notation "I₀" => (JetIndex d (jetOrder m) × (Fin d → Fin (m^k)))

open Q484.ChartPhysical Q484.FourierCut

open Q484.OneEquation Q484.TraceComplex Q484.OnePlaceFull Q484.ExtensionsFull
open scoped NumberField

open Q484.Local Q484.Crystal Q484.Division NumberField IsDedekindDomain
local notation "Rows" => (Fin d → ZMod (m^k))
theorem orbitProjectiveModel {I Y Z : Type} [LinearOrder I] [AddCommGroup Y] [AddCommGroup Z]
    [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))] {L : Type} [Field L] [NumberField L] [NumberField F]
    [Algebra L F] [IsScalarTower ℚ L F] [Nonempty Copies]
    (D : ℝ) (e₁ power c₀ : ℕ) (E C₀ u T A C : ℝ)
    (S : AddSubgroup ((Fin k → Fin d) → ZMod (m^k)))
    [DistribMulAction (F ≃ₐ[L] F) Y] [DistribMulAction (F ≃ₐ[L] F) Z]
    (e : Fin d ≃ Col I (PairIndex I))
    (P₀ Q : Y) (hQ : m^k • Q = P₀) (fixed : ∀ g : F ≃ₐ[L] F, g • P₀ = P₀)
    (basis : killedBy (m^k) Y ≃+ TorsionCoords I (m^k))
    (β : killedBy (m^k) Z ≃+ ZMod (m^k) × ZMod (m^k))
    (direction : Fin d → ℂ)
    (σ : F →ₐ[ℚ] ℂ) (imag : L) (himag : imag^2 = -1)
    (idx : Fin (k*(⌈X m^3⌉₊*d)) ≃ Fin k × Copies × Fin d)
    (M V : Fin k → Matrix (Fin d) (Fin d) ℂ) (hVM : ∀ t, V t * M t = 1)
    (hbase : (Fin k → Fin d) → L)
    (h₀ : (Fin k → Fin d) → F) (hbase₀ : ∀ i, h₀ i = algebraMap L F (hbase i))
    (hdir : globalFullTransform M (fun i => σ (h₀ i)) = fun x => ∏ t, direction (x t))
    (ζ : F) (hζ : σ ζ = ZMod.stdAddChar (1 : ZMod (m^k))) (hroot : ζ ^ (m^k) = 1)
    (B b : ℝ) (hB : 1 ≤ B) (hB' : B ≤ (m:ℝ)^A) (hb : 1 ≤ b) (hb' : b ≤ (m:ℝ)^A)
    (hM : ∀ t i j, ‖M t i j‖ ≤ B) (hV : ∀ t i j, ‖V t i j‖ ≤ B)
    (hdv : ∀ i, (c₀:F)*h₀ i ∈ (integralClosure ℤ F).toSubring)
    (hall : ∀ ψ : F →+* ℂ, ∀ i, ‖ψ (h₀ i)‖ ≤ b) (hb₁ : b ≤ (m:ℝ)^power) (hB₁ : B ≤ (m:ℝ)^power)
    {T₁ P₁ : Type} (denom : T₁ → P₁)
    (proj : ZMod (m^k) → Y → (Bool → Fin 2 → Z) → T₁ → P₁ → F)
    (hpj : ∀ (γ : F ≃ₐ[L] F) a z Y t, ∃ v : Fˣ, ∀ j,
      γ (proj a z Y t j) = (v : F) * proj a (γ • z) (fun s i => γ • Y s i) t j)
    (q : ℕ) [Fact q.Prime] (place : Ideal (𝓞 L)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(q : ℤ)})] (recvHeight : ℝ)
    (fw : complexBallApproximation F)
    (sample : Finset Rows) (hs₁ : sample.Nonempty) (p B₁ c : ℕ) (hp : p^2 ≤ sample.card)
    (hp' : (smoothR m)^31 ≤ (p:ℝ))
    (badF : FinitePlace F → Finset Rows) (badF' : InfinitePlace F → Finset Rows)
    (hf : ∀ l x, (sample.filter fun y => x+y ∈ badF l).card ≤ c)
    (ha : ∀ l x, (sample.filter fun y => x+y ∈ badF' l).card ≤ c)
    (side : Bool) (hi : ∀ j, Set.InjOn (purePair (N := (m^k)) e side j) ↑sample) (H : ℝ) (hh : 0 ≤ H) (hb₂ : ballThreshold F + sample.card * H ≤ B₁ * Real.log 2)
    (a : R₀ × BoundedFrequency d m → Rows → (Fin d → ℕ) → F)
    (hrow : ∀ i, jointEnvelope (K := F) (fun z => ∃ u k, (∑ j, k j) ≤ jetOrder m ∧ a u i k = z) H)
    (b₁ : FinitePlace F → ℝ) (aa : InfinitePlace F → ℝ)
    (reg : ∀ (l : FinitePlace F) u i, i ∉ badF l → i ∉ pureSet β e side → ∀ k, (∑ j, k j) ≤ jetOrder m →
      l (a u i k) ≤ (2 : ℝ) ^ b₁ l)
    (reg' : ∀ (l : InfinitePlace F) u i, i ∉ badF' l → i ∉ pureSet β e side → ∀ k, (∑ j, k j) ≤ jetOrder m →
      ‖l.embedding (a u i k)‖ ≤ (2 : ℝ) ^ aa l)
    (A₁ Hbudget : ℝ) (hA₁ : 0 ≤ A₁)
    (hcst : 1 + ((c+2:ℕ):ℝ) * (((sample.card : ℝ)+1)^(c+2) * (((sample.card : ℝ)+1)^(c+2) + 1)) ≤ (2 : ℝ) ^ A₁)
    (hb₀ : ∀ w, 0 ≤ b₁ w) (haa : ∀ w, 0 ≤ aa w)
    (hbudget : ∀ q, coefficientCost q b₁ aa ≤ Hbudget)
    (hrate : ∀ v : ↥(primesOverFinset place (𝓞 F)), b₁ (FinitePlace.mk (vPrime (NeZero.ne place) v)) ≤
        receivingCost q recvHeight (FinitePlace.mk (vPrime (NeZero.ne place) v)))
       (aMax : ℝ) (hmax : ∀ v, aa v ≤ aMax)
    (hcost : (B₁ + Hbudget + Real.log ((sample.card.factorial : ℝ)^(c+2)) / Real.log 2 + A₁) *
      Real.log 2 ≤ (m:ℝ)*(smoothR m)^u*Real.log 2)
    (hbound : (2:ℝ)^aMax + ((c+2:ℕ):ℝ) * (((sample.card:ℝ)+1)^(c+2) *
      ((2:ℝ)^aMax * ((sample.card:ℝ)+1)^(c+2) + 1)) ≤ (2:ℝ)^((m:ℝ)*(smoothR m)^u))
    (bad : ℕ) (hbad : (bad:ℝ) + (Fintype.card A₀:ℝ) * (2 * ((c+2:ℕ):ℝ)) / (smoothR m)^31 ≤
      C*((smoothR m)^30)⁻¹*Fintype.card A₀)
    (hfield : (Module.finrank ℚ F:ℝ) + Q484.Division.rootDiscr F ≤ (m:ℝ)^e₁)
    (ℓ : ℕ) (hℓ : ℓ ≤ m^2) (hl : 0 < ℓ) (hs : 1 ≤ smoothR m)
    (hn : ℓ * ⌊smoothR m⌋₊ ^ 40 ≤ m^k)
    :
    let point := orbitProjectiveGrid Q basis β e 1 proj
    let act := columnProduct (columnLinear (m^k) P₀ Q hQ fixed basis) (pureRepresentation (m^k) β)
    let left := fun (r : R₀) (w : BoundedFrequency d m) =>
      productJet (jetOrder m) (fun x : G => a (r,w) x.toAdd)
    (∀ (χ : G → G →* Fˣ), (∀ x y, (χ x y : F) = ζ ^ (dotProduct x.toAdd y.toAdd).val) →
      ∀ (r : R₀) (w : BoundedFrequency d m), ∃ L' E' : Matrix A₀ A₀ ℂ,
      (left r w).map σ.toRingHom = frequencyIdeal σ.toRingHom (fun _ => χ) divisionQ
        divisionQ_bijective (fun a => M a.1) (jetOrder m) r w + L' + E' ∧
      L'.rank ≤ bad ∧ ∀ i j, ‖E' i j‖ ≤ (2:ℝ)^(-((m:ℝ)*(smoothR m)^T))) →
    let R := ⌊smoothR m⌋₊
    let P := (m:ℝ)*D^(2*exponent d k)
    (3 * (ℓ * R ^ 40) : ℕ) ≤ P*(smoothR m)^C₀ →
    (∀ (r : R₀) (w : BoundedFrequency d m),
      ∃ (pol : (Fin d → ℕ) → MvPolynomial (T₁ × P₁) L)
        (chart cut : Finset G) (Ω : Set (Fin d → ℝ)) (η : ℝ) (H bits : ℕ)
        (f : (Fin d → ℂ) → ℂ),
      chart.card * R^40 ≤ Fintype.card G ∧ cut.card * R^40 ≤ Fintype.card G ∧
      retainedJets Ω η ℓ H bits (jetOrder m) (symbolDirections (M r.1)) f ∧
      (Fintype.card A₀:ℝ)*(1/2:ℝ)^bits ≤ (2:ℝ)^(-(P*(smoothR m)^(2:ℝ))) ∧
      (2*(m:ℝ)^2+1)^d * 2^H ≤ 2^(P*(smoothR m)^C₀) ∧
      (∀ x ∉ cut, 3 * η ≤ Metric.infDist (Q484.FourierCut.gridPoint (residuePoint x.toAdd)) Ωᶜ) ∧
      (∀ x ∉ chart, ∀ t, point x t (denom t) ≠ 0) ∧
      (∀ x, (∀ t, point x t (denom t) ≠ 0) → ∀ i : Fin d → ℕ, (∑ j, i j) ≤ jetOrder m →
        a (r,w) x.toAdd i = orbitBaseJet denom (point x) (pol i)) ∧
      ∀ x, (∀ t, point x t (denom t) ≠ 0) →
        3 * η ≤ Metric.infDist (Q484.FourierCut.gridPoint (residuePoint x.toAdd)) Ωᶜ →
        ∀ i : Fin d → ℕ, (∑ j, i j) ≤ jetOrder m →
          σ (a (r,w) x.toAdd i) = holoMultiDeriv (symbolDirections (M r.1)) i f
            (fun j => (Q484.FourierCut.gridPoint (residuePoint x.toAdd) j : ℂ)) /
              ∏ j, ((i j).factorial : ℂ)) →
    ModelAt L F k d m D e₁ power c₀ E ((2:ℝ)^30*((2*d+2:ℕ) + ((2*(c+2):ℕ):ℝ)))
      C₀ u T A C S (fun γ => orbitGridUnit e (act γ)) direction := by
  intro point act left hleft R P hside jets
  letI : Finite (BoundedFrequency d m) := by
    let f : BoundedFrequency d m → Fin d → Set.Icc (-(m:ℤ)) (m:ℤ) :=
      fun w i => ⟨w.val i,by have h := w.property i; constructor <;> omega⟩
    exact Finite.of_injective f (fun x y h => Subtype.ext (funext fun i =>
      congrArg Subtype.val (congrFun h i)))
  letI : Fintype (BoundedFrequency d m) := Fintype.ofFinite _
  obtain ⟨U,rank,env,_,size⟩ := orbitPureCorrection β e (J := jetOrder m) q place recvHeight fw
    sample hs₁ p B₁ c hp (smoothR m) (by linarith) hp' badF badF' hf ha side hi H hh hb₂
    a hrow b₁ aa reg reg' A₁ Hbudget hA₁ hcst hb₀ haa hbudget hrate aMax hmax
  obtain ⟨den,hne,hlog,hden⟩ := env.ideal
  have hr : 0 < smoothR m := by linarith
  let eqv : A₀ ≃ (JetIndex d (jetOrder m) × Rows) :=
    Equiv.prodCongr (Equiv.refl _) (show G ≃ Rows from ⟨Multiplicative.toAdd,Multiplicative.ofAdd,fun _ => rfl,fun _ => rfl⟩)
  let U' := U.submatrix eqv eqv
  have hrr : ((1-U').rank:ℝ) * (smoothR m)^31 ≤ (Fintype.card A₀:ℝ) * (2 * ((c+2:ℕ):ℝ)) := by
    have he : 1-U' = (1-U).submatrix eqv eqv := by
      ext i j
      simp only [U', Matrix.sub_apply, Matrix.submatrix_apply, Matrix.one_apply, Equiv.apply_eq_iff_eq]
    rw [he,Matrix.rank_submatrix,Fintype.card_congr eqv]
    exact rank
  have hmul (r : R₀) (w : BoundedFrequency d m) (i j : A₀) :
      (productJet (jetOrder m) (a (r,w)) * U) (eqv i) (eqv j) = (left r w * U') i j := by
    rw [Matrix.mul_apply,Matrix.mul_apply,← Equiv.sum_comp eqv]
    apply Finset.sum_congr rfl
    intro l _
    simp only [left,productJet,shiftedJet,Matrix.of_apply,globalJetOrder,Equiv.coe_fn_mk,Equiv.Perm.one_apply,
      eqv,Equiv.prodCongr_apply,Prod.map,Equiv.refl_apply,U',Matrix.submatrix_apply]
    try rfl
  refine orbitBaseJetAt D e₁ power c₀ E C₀ u T A C S e act direction σ imag himag idx M V hVM
    hbase h₀ hbase₀ hdir ζ hζ hroot B b hB hB' hb hb' hM hV hdv hall hb₁ hB₁ left denom point
    (orbitProjectiveGrid_map P₀ Q hQ fixed basis β e 1 proj hpj) U' bad ?_ hleft den hne
    (hlog.trans hcost) ?_ ?_ hfield fw ℓ (2*(c+2)) hℓ hl hs hn ?_ hside ?_
  · rw [Nat.cast_add]
    exact (add_le_add le_rfl ((le_div_iff₀ (by positivity : 0 < (smoothR m)^31)).mpr hrr)).trans hbad
  · intro r w i j
    exact hden _ ⟨(r,w),eqv i,eqv j,hmul r w i j⟩
  · intro r w τ i j
    rw [← hmul r w i j]
    exact (size τ (r,w) (eqv i) (eqv j)).trans hbound
  · have hle := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
      (Nat.floor_le (by linarith : 0 ≤ smoothR m)) 31) (Nat.cast_nonneg (α:=ℝ) (1-U').rank)).trans hrr
    rw [mul_comm (Fintype.card A₀:ℝ)] at hle
    exact_mod_cast hle
  intro r w
  obtain ⟨pol,chart,cut,Ω,η,H',bits,f,hj⟩ := jets r w
  exact ⟨fun x => a (r,w) x.toAdd,pol,chart,cut,Ω,η,H',bits,f,rfl,hj⟩
#print axioms orbitProjectiveModel
end Q484.Height

