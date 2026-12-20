import Q484.SignedFull.SplitAnalyticModel
import Q484.MixedFull.CharacterFrequency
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
local notation "Copies" => Fin ⌈(X m)^3⌉₊
local notation "R₀" => (Fin k × Copies)
local notation "G" => Multiplicative (Fin d → ZMod (m^k))
local notation "A₀" => (JetIndex d (jetOrder m) × G)
local notation "I₀" => (JetIndex d (jetOrder m) × (Fin d → Fin (m^k)))

open Q484.ChartPhysical Q484.FourierCut

open Q484.QuantTheta Q484.Local MvPolynomial

theorem model_of_actual_phase {A U₁ T₁ : Type} [Fintype A] [DecidableEq A] [Fintype U₁] [Fintype T₁]
    (D E : ℝ) (target : Option ℝ) (power : ℕ) (K Cside C : ℝ)
    (σ τ : F →+* ℂ) (ζ : F) (χ : G → G →* Fˣ)
    (hζ : σ ζ = ZMod.stdAddChar (1 : ZMod (m^k))) (hroot : ζ ^ (m^k) = 1)
    (hχ : Function.Injective χ)
    (hval : ∀ x y, (χ x y : F) = ζ ^ (dotProduct x.toAdd y.toAdd).val)
    (h₀ : (Fin k → Fin d) → F)
    (M V : Fin k → Matrix (Fin d) (Fin d) ℂ)
    (hVM : ∀ t, V t * M t = 1)
    (hh : ∀ i, ‖τ (h₀ i)‖ ≤ (m:ℝ)^power)
    (hM : ∀ t i j, ‖M t i j‖ ≤ (m:ℝ)^power)
    (hV : ∀ t i j, ‖V t i j‖ ≤ (m:ℝ)^power)
    (L : ℕ) (hl : 0 < L) (hs : 1 ≤ smoothR m)
    (hn : L * ⌊smoothR m⌋₊ ^ 40 ≤ m^k) (ha : (2:ℝ)^30 * (2*d+2:ℕ) ≤ K)
    (hm : L ≤ m^2)
    (x : (U₁ ⊕ T₁) → F) (e : G ≃ A) (s : Equiv.Perm A)
    (Q : R₀ × BoundedFrequency d m → A → (Fin d → ℕ) → MvPolynomial (U₁ ⊕ T₁) F)
    (row : A → ℕ) (omega : A → T₁ → Fˣ)
    (a : R₀ × BoundedFrequency d m → T₁ → ℤ) (t : Fin d)
    (w : R₀ × BoundedFrequency d m → Fin d → F) (order : ℕ) :
    let R := ⌊smoothR m⌋₊
    let P := (m:ℝ)*D^(2*exponent d k)
    (3 * (L * R ^ 40) : ℕ) ≤ P*(smoothR m)^Cside →
    (∃ g : (Matrix (Fin d) (Fin d) (ZMod (m^k)))ˣ, ∀ (r : R₀) (u : BoundedFrequency d m),
      AnalyticRow (jetOrder m) m L R τ x g (M r.1) e s (Q (r,u)) row omega (a (r,u)) t (w (r,u)) order
        ((2:ℝ)^(-(P*(smoothR m)^(target.elim 2 (fun t => max (E+3) t + 4)))))
        (2^(P*(smoothR m)^C))) →
    let jet := fun i b => correctedTorusJet U₁ (row b) (m^k) (omega b) (a i) t (markedWeight U₁ (a i) t (w i)) order
    let p := Equiv.prodCongr (Equiv.refl (JetIndex d (jetOrder m))) e
    let raw := fun i => productJet (jetOrder m) (fun b => jetConvolution (Q i b) (jet i b))
    let left := fun r u => (waveShear ((p.trans (productPerm d (jetOrder m) s)).trans p.symm)
        ((raw (r,u)).submatrix p p)).map (eval x)
    ∃ g : (Matrix (Fin d) (Fin d) (ZMod (m^k)))ˣ,
      Q484.CompareFull.Split.LocalModel D E target power K Cside C g (globalFullTransform M (fun i => τ (h₀ i))) τ
        divisionQ (fun _ => χ) h₀ ζ left := by
  intro R P hside rows jet p raw left
  obtain ⟨g,hg⟩ := rows
  obtain ⟨κ,hκ,phases⟩ := divisionFrequencies (α := Fin k) (β := Fin ⌈(X m)^3⌉₊) σ ζ hζ hroot χ hval τ g
  refine ⟨g, model_of_analytic D E target power K Cside C g _ τ divisionQ (fun _ => χ) h₀ ζ left
    κ M V (fun _ => hχ) hκ hVM rfl hh hM hV L hl hs hn ha hside
    (fun _ z => g.val.mulVec z.toAdd) (fun r => (phases r).1)
    (fun r => (phases r).2.2) hm x e s ?_⟩
  intro r u
  exact ⟨g,Q (r,u),row,omega,a (r,u),t,w (r,u),order,fun _ => rfl,hg r u,rfl⟩

#print axioms model_of_actual_phase
end Q484.Mixed.Split

