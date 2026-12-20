import Q484.QuantFull.AnalyticProduct
import Q484.QuantFull.AlphaReceive
namespace Q484.QuantTheta
open Q484.Mixed Q484.Local Q484.Division
open Q484.CompareFull Q484.Main
open Q484.TraceNext Q484.OnePlaceFull
open Q484.TraceComplex
open Q484.ExtensionsFull
open Q484.Quant Q484.TraceFull Q484.HeightGrid Q484.Upper
open Q484.Criterion Q484.Tensor Q484.Spectral Q484.Smooth Q484.Readout Real
open scoped Matrix Classical NumberField
open IsDedekindDomain
set_option maxHeartbeats 14000000
set_option maxRecDepth 8192
open Filter Q484.Scales

open Q484.Perimeter Asymptotics

open Q484.Corners Q484.Compression Q484.General Q484.MovingCompare
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 1000000
set_option maxRecDepth 16384


open NumberField

open Q484.Stopping

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 30000000
open Q484.PositiveSection
variable {I₁ T₂ L₀ : Type} [Fintype I₁] [Fintype T₂] [DecidableEq I₁] [DecidableEq T₂] [Nonempty (I₁ ⊕ T₂)]
    [NormedField L₀] [CharZero L₀] [IsUltrametricDist L₀] {r t : ℕ} {E : ℝ} {x₀ : (I₁ ⊕ T₂) → L₀}

open Q484.OneEquation Q484.ChartPhysical Q484.FourierCut Q484.Arch
set_option linter.unusedVariables false
theorem alphaProduct (seq : QuantitativeInput r t E x₀) (L : Type) [Field L] [NumberField L] [Algebra L ℂ]
    (M : ℕ → ℕ) (D : ℕ → ℕ) (d p : ℕ) [Fact p.Prime] (ιe : Fin d ≃ Letter (I₁ ⊕ T₂)) (E₀ z K₀ C₀ accuracy : ℝ)
    (b₀ cGrid : ℝ) (u T C : ℝ) (i₀ : ℕ)
    (K : Type) [Field K] [NumberField K] [Algebra L K] [FiniteDimensional L K]
    (v₀ : Ideal (𝓞 L)) [v₀.IsMaximal] [v₀.LiesOver (Ideal.span {(p : ℤ)})]
    (point : ∀ v, (I₁ ⊕ T₂) → receiveField K p v₀ v)
    (τ : ℂ) (U₀ : Matrix (I₁ ⊕ T₂) (I₁ ⊕ T₂) ℂ) (v₁ : (I₁ ⊕ T₂) → ℂ)
    [NeZero (M i₀^(Fintype.card (I₁ ⊕ T₂)*r))]
    (σ₀ : K →ₐ[ℚ] ℂ) (ζ : K)
    (hζ : σ₀ ζ = ZMod.stdAddChar (1 : ZMod (M i₀^(Fintype.card (I₁ ⊕ T₂)*r))))
    (hroot : ζ ^ (M i₀^(Fintype.card (I₁ ⊕ T₂)*r)) = 1)
    (run : ProductDivisionAt seq L M D d p ιe E₀ z K₀ C₀ accuracy b₀ cGrid u T C i₀ K v₀ point τ U₀ v₁)
    (data : alphaReceive L (M i₀) (D i₀) (Fintype.card (I₁ ⊕ T₂)*r) d p ιe
      ((1+seq.θ)*exponent d (Fintype.card (I₁ ⊕ T₂)*r)/2)
      E₀ K₀ C₀ accuracy b₀ cGrid u T C K v₀ point τ U₀ v₁ σ₀) : False := by
  let k := Fintype.card (I₁ ⊕ T₂)*r
  let m := M i₀
  let N := m^k
  let J₀ := jetOrder m
  let places := primesOverFinset v₀ (𝓞 K)
  let Kv := receiveField K p v₀
  let embed := fun v => algebraMap K (Kv v)
  unfold alphaReceive at data
  rw [show precision ((1+seq.θ)*exponent d k/2) m (D i₀) =
    (m:ℝ)*(D i₀:ℝ)^((1+seq.θ)*exponent d k) by unfold precision; rw [show 2 * ((1+seq.θ)*exponent d k/2) = (1+seq.θ)*exponent d k by ring] ] at data
  refine data False ?_
  intro nz nb W _ _ e₀ shift a P cut hN rad hr hr1 hrad hu row ζ₁ y₀ hζ₁ hy
    χ t₀ weights proj trim except deleted D₁ H cost A B ε H₁ H₃ A₁ hBr hweights hc hB hrw hχ hD herr hp hbad hH hlim hcost
    w W₁ b Q Y π₀ Z raw φ sample ha hz arch height hsample e left bad hbad₀ hleft hjoint hsize hZ
    ℓ a₀ a₁ hl hs hn hK hb hside hm hcount node
  have hcorrect := (projectedLeft e Z proj σ₀.toRingHom
    (autoFrequency (M i₀^k) (fun _ : Fin k => mixedPeriod ιe τ U₀ v₁) (jetOrder (M i₀)))
    bad _ hleft).2
  have pn : (1:ℝ) < (p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hpv (v : ↥places) : ‖(p : Kv v)‖ = (p:ℝ)⁻¹ := receive_norm_cast K p v₀ v
  have hsmall (v : ↥places) : ‖(p : Kv v)‖ < 1 := by rw [hpv]; exact inv_lt_one_of_one_lt₀ pn
  have hrp (v : ↥places) : rad^(p-1) ≤ ‖(p : Kv v)‖ := by rw [hpv]; exact hrad
  letI : ∀ v, NontriviallyNormedField (Kv v) := fun v =>
    { (inferInstance : NormedField (Kv v)) with non_trivial := ⟨(p : Kv v)⁻¹, by
        rw [norm_inv, hpv, inv_inv]; exact pn⟩ }
  obtain ⟨hW,hbw⟩ := integerWeight places Kv embed point p (Fact.out : p.Prime) rad hr hr1 hsmall hrp hu χ t₀ weights hBr
  have hclose := correctedSamples places Kv embed point shift p N cut (Fact.out : p.Prime)
    hN rad hr hr1 hsmall hrp hu row ζ₁ y₀ hζ₁ hy χ t₀ w W₁ hc hB (fun v u _ i => hW v u i) (fun v u _ i => hbw v u i)
  have hdeg : ∀ u y j, (∑ i, j i) ≤ J₀ → (Q u y j).totalDegree ≤ cut + J₀*1 :=
    fun u y j hj => correctedTorusJet_degree _ _ _ _ _ _ _ _ hj (fun i => markedWeight_degree _ _ _ _)
  have hraw : jointEnvelope (K := K) (fun z => ∃ u i j d,
      ((raw u * trim.map (MvPolynomial.C : K →+* MvPolynomial (I₁ ⊕ T₂) K) : Matrix Y Y (MvPolynomial (I₁ ⊕ T₂) K)) i j).coeff d = z) cost := by
    rcases height with h | ⟨hP,htrim,hsum⟩
    · exact h
    have hj := correctedJoint J₀ cut N 1 A₁ (Real.log (max 1 A₁)) row ζ₁ χ t₀ W₁ (NeZero.pos N) hrw hζ₁ hχ
      (fun u y i => markedWeight_degree _ _ _ _)
      (markedWeightHeight K I₁ A₁ χ t₀ (fun u (_ : W) => weights u) hχ (fun u _ i => hweights u i))
      P D₁ H₁ hp hP trim H₃ htrim
    exact hj.2.mono (fun _ h => h) hsum
  refine run σ₀ ζ hζ hroot left hbad₀ ?_ hjoint hsize hZ
    W e shift a b P Q proj trim except deleted D₁ (cut+J₀*1) H cost A (B^J₀) ε
    ((1/2:ℝ)^(cut+1)*B^J₀) hD herr hp hdeg hbad hH hlim hcost ha
    (fun v u y _ j hj => hclose v u y j hj) hz arch hraw hsample (fun _ _ => rfl)
    (2^30*a₀) (K₀ - 2^30*a₀) (by ring)
    ℓ a₀ a₁ hl hs hn le_rfl (by linarith only [hK]) hb hside ?_
  · intro char hval r₁ w₁
    erw [frequencyIdeal_eq_auto σ₀ ζ hζ char hval (fun _ : Fin k => mixedPeriod ιe τ U₀ v₁) J₀ r₁ w₁]
    exact hcorrect r₁ w₁
  intro v hv i ψ x M₁ left₁ I₀
  obtain ⟨g₁,rows⟩ := node v hv i ψ
  refine ⟨g₁,?_⟩
  intro r u basis
  obtain ⟨V,prm,flat,s₀,L₀,chart,deleted₁,Ω₁,η,H₀,bits,f,hVM,hp₁,hc₁,ht,hjet,ht₀,hw,hε,hW,htube,hg⟩ :=
    rows r u
  obtain ⟨inv,err,block,Z₁,h₁,h₂,h₃,h₄,h₅,h₆⟩ :=
    markedTorusGridBox (J:=J₀) (m:=m) ψ.toRingHom (fun a => (x a : K))
      g₁ (M₁ r.1) V hVM hl (Nat.floor_pos.mpr hs) hn hm e₀ (shift v) prm flat hp₁
      (P (r,u)) row ζ₁ (χ (r,u)) t₀ (w (r,u) (e₀ 1)) cut s₀ L₀ chart deleted₁ hc₁ ht
      f hjet ht₀ hw hε hW htube hg
  exact ⟨inv,err,block,Z₁,h₁,h₂,h₃,h₄.trans (Nat.mul_le_mul_right _ hcount),h₅,h₆⟩

#print axioms alphaProduct
end Q484.QuantTheta
