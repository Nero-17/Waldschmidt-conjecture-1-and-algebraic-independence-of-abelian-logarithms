import Q484.QuantFull.AnalyticRow
import Q484.SignedFull.SplitSignedModel
import Q484.MixedFull.SignedSample
import Q484.SignedFull.SplitBoxModel
import Q484.MixedFull.BoxRank
namespace Q484.Mixed.Split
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
local notation "β" => Fin ⌈(X m)^3⌉₊
local notation "R₀" => (Fin k × β)
local notation "G" => Multiplicative (Fin d → ZMod (m^k))
local notation "A₀" => (JetIndex d (jetOrder m) × G)
local notation "I₀" => (JetIndex d (jetOrder m) × (Fin d → Fin (m^k)))

open Q484.ChartPhysical Q484.FourierCut

open Q484.QuantTheta Q484.Local MvPolynomial

theorem model_of_analytic {A U₁ T₁ : Type} [Fintype A] [DecidableEq A] [Fintype U₁] [Fintype T₁] (D E : ℝ) (target : Option ℝ) (power : ℕ) (K Cside C : ℝ)
    (g : (Matrix (Fin d) (Fin d) (ZMod (m^k)))ˣ)
    (direction : (Fin k → Fin d) → ℂ) (τ : F →+* ℂ)
    (q : R₀ → G → Fin d → ZMod (m^k)) (χ : R₀ → G → G →* Fˣ)
    (h₀ : (Fin k → Fin d) → F) (ζ : F)
    (left : R₀ → BoundedFrequency d m → Matrix A₀ A₀ F)
    (κ : (ZMod (m^k))ˣ) (M V : Fin k → Matrix (Fin d) (Fin d) ℂ)
    (hχ : ∀ r, Function.Injective (χ r))
    (hζ : τ ζ = ZMod.stdAddChar κ.val)
    (hVM : ∀ t, V t * M t = 1)
    (hdir : globalFullTransform M (fun i => τ (h₀ i)) = direction)
    (hh : ∀ i, ‖τ (h₀ i)‖ ≤ (m:ℝ)^power)
    (hM : ∀ t i j, ‖M t i j‖ ≤ (m:ℝ)^power)
    (hV : ∀ t i j, ‖V t i j‖ ≤ (m:ℝ)^power)
    (L : ℕ) (hl : 0 < L) (hs : 1 ≤ smoothR m)
    (hn : L * ⌊smoothR m⌋₊ ^ 40 ≤ m^k) (ha : (2:ℝ)^30 * (2*d+2:ℕ) ≤ K) :
    let R := ⌊smoothR m⌋₊
    let P := (m:ℝ)*D^(2*exponent d k)
    let q' := globalFrequencies κ (↑g⁻¹) q
    (3 * (L * R ^ 40) : ℕ) ≤ P*(smoothR m)^Cside →
    ∀ (y : R₀ → G → Fin d → ZMod (m^k)),
    (∀ r, Function.Bijective (q' r)) →
    (∀ r x z, τ (χ r x z : F) = ZMod.stdAddChar (dotProduct (q' r x) (y r z))) →
    L ≤ m^2 →
    ∀ (x : (U₁ ⊕ T₁) → F) (e : G ≃ A) (s : Equiv.Perm A),
    (∀ r u, ∃ (h : (Matrix (Fin d) (Fin d) (ZMod (m^k)))ˣ)
      (Q : A → (Fin d → ℕ) → MvPolynomial (U₁ ⊕ T₁) F)
      (row : A → ℕ) (omega : A → T₁ → Fˣ) (a : T₁ → ℤ) (t : Fin d)
      (w : Fin d → F) (order : ℕ),
      (∀ z : G, y r z = h.val.mulVec z.toAdd) ∧
      AnalyticRow (jetOrder m) m L R τ x h (M r.1) e s Q row omega a t w order
        ((2:ℝ)^(-(P*(smoothR m)^(target.elim 2 (fun t => max (E+3) t + 4)))))
        (2^(P*(smoothR m)^C)) ∧
      let jet := fun b => correctedTorusJet U₁ (row b) (m^k) (omega b) a t (markedWeight U₁ a t w) order
      let p := Equiv.prodCongr (Equiv.refl (JetIndex d (jetOrder m))) e
      let raw := productJet (jetOrder m) (fun b => jetConvolution (Q b) (jet b))
      left r u = (waveShear ((p.trans (productPerm d (jetOrder m) s)).trans p.symm)
        (raw.submatrix p p)).map (eval x)) →
    Q484.CompareFull.Split.LocalModel D E target power K Cside C g direction τ q χ h₀ ζ left := by
  intro R P q' hside y hq hp hm x e s boxes
  refine model_of_signed D E target power K Cside C g direction τ q χ h₀ ζ left κ M V hχ hζ hVM
    hdir hh hM hV L (2*d+2) hl hs hn ha hside y hq hp ?_
  intro r u
  obtain ⟨h,Q,row,omega,a,t,w,order,hy,analytic,eq⟩ := boxes r u
  obtain ⟨V₀,perm,flat,s₀,L₀,chart,cut,Ω,η,H,bits,f,hinv,hp',hc,ht,hjet,ht₀,hw,hε,hW,htube,hg⟩ := analytic
  have yy : y r = fun z : G => h.val.mulVec z.toAdd := funext hy
  rw [yy, eq]
  exact markedTorusGridBox (m := m) (J := jetOrder m) τ x h (M r.1) V₀ hinv hl
    (Nat.floor_pos.mpr hs) hn hm e s perm flat hp' Q row omega a t w order s₀ L₀ chart cut hc ht f
    hjet ht₀ hw hε hW htube hg
end Q484.Mixed.Split

