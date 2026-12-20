import Q484.JointCrystal.ManyArithmeticChosen
import Q484.JointCrystal.ManyArithmeticPacking
import Q484.SignedFull.SplitCommonPhysicalModels
import Q484.SignedFull.RegisterMono
import Q484.JointCrystal.ManyArithmeticPrecise
import Q484.JointCrystal.ManyArithmeticApprox
import Q484.JointCrystal.ManyArithmeticAccuracy
import Q484.JointCrystal.ManyArithmeticExtension
import Q484.JointCrystal.ManyArithmeticOrbitMatrix
import Q484.SingleCrystal.ModelRoundMask
import Q484.Criterion.SlicePosition
open Q484.TraceNext Q484.TraceFull Q484.Corners Q484.CompareFull Asymptotics
open Q484.SingleCrystal Q484.HeightGrid Q484.Upper Q484.ExtensionsFull Q484.MovingCompare
set_option maxRecDepth 8192
namespace Q484.JointCrystal
open NumberField IsDedekindDomain Q484.CrystalFull Q484.Crystal Q484.Smooth Q484.Tensor Q484.Quant Q484.Scales Filter Q484.Readout Q484.Spectral Q484.Criterion Polynomial Real

set_option maxHeartbeats 6500000 in
theorem many_arithmetic_uniform {m₀ D₀ : ℕ → ℕ} (scale : PaperScale m₀ D₀) {k d : ℕ} (hk : 2 ≤ k) (hd : 0 < d) (ha : 0 < exponent d k)
    (initial : ℕ → ℝ) (hi₀ : ∀ c : ℝ, initial =o[atTop] (fun i => (auxU k (m₀ i):ℝ)^(-c)))
    (gridExp a l e : ℕ) (S : Type) [Fintype S] [DecidableEq S] :
    ∀ᶠ n in atTop, let m := m₀ n; let U := auxU k m; let r := m^11
    let budget := (2:ℝ)^(-((U:ℝ)^390))
    ∀ {Γ : Type} {K F E₁ : Type}
      [Field F] [NumberField F] [Field K] [NumberField K] [Algebra K F] [FiniteDimensional K F] [Algebra K ℂ] [IsScalarTower ℚ K F]
      [NormedAddCommGroup E₁] [NormedSpace ℂ E₁]
      (ii : K) (hi : ii^2 = -1) [DecidablePred (pairedProlongation (F := F) K)]
      (p : ℕ) [Fact p.Prime] [(Ideal.span {(p : ℤ)}).IsMaximal]
      (place : Ideal (RingOfIntegers K)) [place.IsMaximal] [place.LiesOver (Ideal.span {(p : ℤ)})]
      (N t h n₁ m₁ N₁ ℓ : ℕ),
    let bits := m₁*ℓ
    let width := Fintype.card (sliceData n₁ m₁ N₁ ℓ)
    let Rows := sliceWords m₁ ℓ × sliceEndpoint n₁ m₁ N₁ ℓ
    let Cols := sliceEndpoint n₁ m₁ N₁ ℓ

    ∀
      (hK : Module.finrank ℚ K ≤ m ^ a) (hN : N ≤ m ^ l) (hF : Module.finrank K F ≤ N ^ e)
      (hbits : bits ≤ U) (ht : t ≤ U^100) (hgrid : t*((0+1)*(2*h+1))+1 ≤ m^gridExp)
      (geometry : (bits:ℝ) + logb 2 width ≤ (U:ℝ)/2),
    let V := Ideal (RingOfIntegers F)
    let G := Option (Letter S) → Fin (t*((0+1)*(2*h+1))+1)
    let places := primesOverFinset place (RingOfIntegers F)
    ∀ [Nonempty ↥places] (read : Rows → Cols → E₁ →L[ℂ] ℂ)
      (Y₀ : V → (F →ₐ[ℚ] ℂ) → Words S h → E₁) 
      (conj : ∀ v ∈ places, ∀ (φ : F →ₐ[K] ℂ) a b w,
        read a b (Y₀ v (conjEmbedding (φ.restrictScalars ℚ)) w) =
          star (read a b (Y₀ v (φ.restrictScalars ℚ) w))),
    let samples := fun v (i : G) => manyWordSum i (Y₀ v)
    let L := ↥places × G × (F →ₐ[K] ℂ)
    let J := (Fin t → Rows) × (Fin t → Cols)
    let Y := fun lift : V → G → F => ∑ v ∈ places, ∑ i, ∑ τ ∈ Finset.univ.filter (pairedProlongation (F := F) K),
      τ (lift v i) • sampleTensorFrob read t (samples v i τ)
    ∀ (planar : PlanarInput Γ) (hs : 0 < bits) (hu : 40 ≤ (U:ℝ)) (hsU : (bits:ℝ) ≤ U)
      (hwidth : 0 < width) 
      (P E τ br cr : ℝ) (hp : (m:ℝ) ≤ P) (he : 0 ≤ E) (hτ : E+3 ≤ τ)
      (hcost : br+cr+2 ≤ E) (hprice : P*smoothR m^(br+cr+2) ≤ (m:ℝ)^12),
    let B := (2:ℝ)^(P*smoothR m^E)
    let price := (2:ℝ)^(P*smoothR m^(br+cr+2))
    let cap := (2:ℝ)^((m:ℝ)^12)
    let ε := (2:ℝ)^(-(P*smoothR m^τ))
    ∀
      (size : ∀ j : L, ∀ a b, ‖read a b (samples j.1.val j.2.1 (j.2.2.restrictScalars ℚ))‖ ≤ B)
      {E' : ℝ} {target : Option ℝ} {power : ℕ} {loss side fee : ℝ}
      {sub : AddSubgroup ((Fin k → Fin d) → ZMod (m^k))}
      {g : (Matrix (Fin d) (Fin d) (ZMod (m^k)))ˣ}
      {direction : (Fin k → Fin d) → ℂ}
      {Ξ : Type} {ψ : F →+* ℂ}
      {I : Type} [Fintype I] [DecidableEq I] {letters : Ξ → Matrix I I F}
      (loc : Q484.CompareFull.Split.LocalizedLetters (D₀ n:ℝ) E' target power loss side fee sub g direction ψ I letters n₁ m₁ N₁ ℓ),
    let ρ := ⌊(Fintype.card I:ℝ)/stationWeight (smoothR m) (initial n)⌋₊
    ∀ (model : ∀ j : L, ∃ A rep : ℕ, physicalTileShape m (D₀ n:ℝ) d k A rep ∧
      RegisterModel (Fin n₁) (Fin rep) n₁ m₁ N₁ ℓ A r ρ cap cap ε
        (fun a b => read a b (samples j.1.val j.2.1 (j.2.2.restrictScalars ℚ))))
,
    let family := planar.stations hs hu hsU
    let legs := (sliceEntries n₁ m₁ N₁ ℓ t).trans (groupLegs bits width t)
    let system := imageSystem family.chain width t
    let value := fun z : J → ℝ => ⨆ b, family.scale * (log ((system b).value (siteBasis bits width t)
      (fun j => (z (legs.symm j) : ℂ))) / log 2)

    ∃ c aux : ℝ, 0 ≤ c ∧ 0 ≤ aux ∧
      c + aux ≤ (bits:ℝ) + log width / log 2 + ((U:ℝ)^100)⁻¹ ∧ 1 ≤ (bits:ℝ) - 2*aux ∧
      let base := (t:ℝ) * ∑ i : Fin (bits+1), edgeExpense bits (stationAbscissa bits (U:ℝ)) (U:ℝ) c aux i.val
      0 ≤ base ∧ ∀ (lift : V → G → F), (∀ j : L, ‖j.2.2 (lift j.1.val j.2.1)‖ ≤ price) →
      ∃ (support : J → Finset ℤ) (coeff : J → ℤ → ℤ),
        let rounded := fun j => dyadicTrunc (support j) (coeff j) m
        ‖Y lift - traceVector rounded‖ ≤
          budget ∧
        Nonempty (ModelData J rounded (value rounded) base ((U:ℝ)^2)) := by
  filter_upwards [many_arithmetic_chosen scale (by omega : 0 < k) gridExp a l e S,
    splitCommonPhysicalModels scale.m_top (tendsto_natCast_atTop_atTop.comp scale.D_top)
      scale.log_R scale.log_D hk hd ha initial hi₀,
    scale.m_top.eventually (eventually_ge_atTop 1)] with n solve dim hm
  intro m U r budget Γ K F E₁ _ _ _ _ _ _ _ _ _ _
    ii hi _ p _ _ place _ _ N t h n₁ m₁ N₁ ℓ bits width Rows Cols hK hN hF hbits ht hgrid geometry
    V G places _ read Y₀ conj samples L J Y planar hs hu hsU hwidth P E τ br cr hp he hτ hcost hprice
    B price cap ε size E' target power loss side fee sub g direction Ξ ψ I _ _ letters loc ρ model
  letI : Nonempty (F →ₐ[K] ℂ) := ⟨IsAlgClosed.lift⟩
  letI : Nonempty G := by unfold G; infer_instance
  letI : Nonempty L := by unfold L; infer_instance
  have hc : 2 / (2:ℝ)^r ≤ cap := by
    refine (div_le_self (by norm_num) (one_le_pow₀ (by norm_num))).trans ?_
    unfold cap
    have h' := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
      (one_le_pow₀ (show (1:ℝ) ≤ m by exact_mod_cast hm) (n:=12))
    simpa only [Real.rpow_one] using h'
  obtain ⟨A,rep,pa,pr,ph,hvol,hgap,hrank,reg⟩ := dim.2 loc
    (fun j : L => fun a b => read a b (samples j.1.val j.2.1 (j.2.2.restrictScalars ℚ)))
    hc (show 0 ≤ cap by unfold cap; positivity) model
  obtain ⟨pack,hw,hι⟩ := many_arithmetic_packing pa pr ph hwidth (le_trans (by decide : 2 ≤ 40) dim.1)
    geometry hvol hgap hrank
  exact solve (H := Fin n₁) (I₁ := Fin rep) ii hi p place N t h n₁ m₁ N₁ ℓ A ρ
    hK hN hF hbits ht hgrid hw (by simpa only [Fintype.card_prod,Fintype.card_fin,← Nat.mul_assoc] using hι)
    read Y₀ conj planar hs hu hsU hwidth (by simpa only [Fintype.card_fin] using pack)
    P E τ br cr hp he hτ hcost hprice size reg
end Q484.JointCrystal


