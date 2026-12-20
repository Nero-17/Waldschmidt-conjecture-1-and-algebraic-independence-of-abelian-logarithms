import Q484.SignedFull.SingleChartDen
import Q484.SignedFull.ClearSliceTerms
import Q484.Local.WaveShear
import Q484.CompareFull.JetDen
import Q484.HeightGrid.NodesCost

namespace Q484.CompareFull
open Q484.Corners Q484.Compression Q484.General Q484.Smooth Q484.TraceNext
open Q484.Local Q484.HeightGrid MvPolynomial
open scoped Classical NumberField
set_option maxHeartbeats 8000000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 16384
variable {k d N : ℕ} [NeZero N] {β G K Vars : Type} [Fintype β] [DecidableEq β]
    [Field K] [NumberField K] [Group G] [Fintype G] [DecidableEq G]
    (P : (↥(allSelections (Fin k) (β × Fin d)) → ZMod N) → Prop)
    [Fintype (Subtype P)] [DecidableEq (Subtype P)]
    (full : Finset (↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ) ⊕ (Fin k → β))) (m J J₀ : ℕ)
    (w : (Fin k → Fin d) → K)
    (χ : (Fin k × β) → G → G →* Kˣ) (ζ : K) (q : (Fin k × β) → G → Fin d → ZMod N)

local notation "Rows" => (Subtype P × ((RetainedBox full m J × (Fin k × β → G)) × (Fin k × β → JetIndex d J₀)))

theorem singlePhysicalDen {Y : Type} [Fintype Y] [DecidableEq Y]
    (p : JetIndex d J₀ × G → Y)
    (op : ((Fin k × β) × BoundedFrequency d m) → Matrix Y Y (MvPolynomial Vars K))
    (π : Equiv.Perm Y) (T : Matrix Y Y K)
    (lift : ((Fin k × β) × BoundedFrequency d m) → Matrix Y Y K)
    {dop prime e c₀ : ℕ} {B : ℝ}
    (hop : ∀ z i j, clearsGrid dop ((op z * (waveShear π T).map
      (C : K →+* MvPolynomial Vars K)) i j))
    (hlift : ∀ z i j, ∃ t : 𝓞 K, ((prime^(2*e):ℕ):K) * lift z i j = algebraMap (𝓞 K) K t)
    (hχ : ∀ r, Function.Injective (χ r)) (hroot : ζ ^ N = 1)
    (hdv : ∀ i j, (c₀:K)*movingDirection β w i j ∈ (integralClosure ℤ K).toSubring)
    (hall : ∀ ψ : K →+* ℂ, ∀ i j, ‖ψ (movingDirection β w i j)‖ ≤ B) (hb : 0 ≤ B)
    (l : SingleAlphabet (Fin k × β) d m) (a b : Rows) :
    let new := fun z => op z * (waveShear π T).map (C : K →+* MvPolynomial Vars K) + (lift z).map C
    let order := J + full.card * (m-1)
    let den := Nat.lcm (Nat.lcm dop (prime^(2*e)))
      (Fintype.card (Fin k × β → G) * c₀ ^ order * order.factorial)
    clearsGrid den (modelReplacement P full m J J₀ (fun r u => (new (r,u)).submatrix p p)
      (fun i => C (w i)) χ ζ q l a b) := by
  intro new order den
  refine singleChartJetDen P full m J J₀ _ w χ ζ q ?_ hχ hroot hdv hall hb
    (Nat.dvd_lcm_right _ _) l a b
  intro r u i j
  have h : clearsGrid (Nat.lcm dop (prime^(2*e))) (new (r,u) (p i) (p j)) :=
    clearsGrid.add_same ((hop (r,u) (p i) (p j)).dvd (Nat.dvd_lcm_left _ _))
      ((clearsGrid.of_scalar (hlift (r,u) (p i) (p j))).dvd (Nat.dvd_lcm_right _ _))
  exact h.dvd (Nat.dvd_lcm_left _ _)

end Q484.CompareFull
