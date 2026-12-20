import Q484.CompareFull.PrincipalInstall
import Q484.CompareFull.PrincipalIndex
import Q484.Compression.GridDiagonal
namespace Q484.MovingCompare
open Q484.Smooth Q484.Stopping Q484.Corners Q484.Compression Q484.CompareFull
open scoped Classical
noncomputable section
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 4500000
set_option maxRecDepth 16384
set_option backward.isDefEq.respectTransparency true
set_option quotPrecheck false
variable {k d B N m n r J J₀ H s : ℕ} [NeZero N] {G K : Type}
    [Group G] [Fintype G] [DecidableEq G] [Field K] [CharZero K]
local notation "P₁" => ↥((fullSelectionIndices (Fin k) (Fin B × Fin d))ᶜ)
local notation "F₁" => collapsedFull P₁ (Fin k → Fin B)
local notation "W₀" => ((Fin k × Fin B → JetIndex d J₀) × (Fin (r-k) → Fin N))

theorem chosenRankedPassive
    (S : AddSubgroup ((Fin k → Fin d) → ZMod N))
    (coord : Fin n ≃ ↥F₁ × (Fin k → Fin d))
    (idx : Fin r ≃ Fin k × Fin B × Fin d)
    (row : ((P₁ → ZMod N) × (Fin k × Fin B → JetIndex d J₀ × G)) × JetIndex (F₁ᶜ).card J ≃ Fin H)
    (col : (Fin k → Fin N) × (((P₁ → ZMod N) × W₀) × JetIndex (F₁ᶜ).card J) ≃ Fin H)
    (τ : K →+* ℂ) (χ : Fin k × Fin B → G → G →* Kˣ) (hχ : ∀ a, Function.Injective (χ a))
    (M D : Fin k → Matrix (Fin d) (Fin d) ℂ)
    (q : Fin k × Fin B → G → Fin d → ZMod N) (hq : ∀ a, Function.Bijective (q a))
    (hDM : ∀ a, D a * M a = 1) (m s : ℕ) :
    let f := Equiv.refl (Fin k → Fin d)
    let orb := orbitEquiv F₁ m J (Multiplicative S)
    let rows := multiJointRows (RetainedBox F₁ m J) (Fin k × Fin B) G d J₀
    let labels := allowedLabels (Fin B) (↑(S.map (targetEquiv N f).toAddMonoidHom) : Set ((Fin k → Fin d) → ZMod N))
    let e := ((Equiv.refl (Subtype labels)).prodCongr rows).trans
      (globalPassiveRow (targetGridLabels f S (Fin B)) orb row)
    let e₀ := passiveEquiv (spectatorEquiv orb ((P₁ → ZMod N) × W₀)) col
    let fr := fun t : Fin (n*s) × Bool =>
      globalRegister q hq idx (uniformPick (activeEmbedding idx (targetGridKey f coord (gridActive t)))) J₀
    let U := fun t => globalPassiveCore (fr t) row col
      (jointMatrix (fun a => simplexSampleU τ (χ a) J₀ (M a.1) (q a)))
    let V := fun t => (globalPassiveCore (fr t) row col
      (jointMatrix (fun a => simplexSampleD τ (χ a) J₀ (D a.1) (q a))).transpose).transpose
    (∀ t, U t * V t = 1) ∧ (∀ t, V t * U t = 1) ∧
    ∀ t, passiveTransport e e₀ (U t) * passiveTransport e₀ e (V t) = 1 ∧
      passiveTransport e₀ e (V t) * passiveTransport e e₀ (U t) = 1 ∧
      ∀ A, passiveTransport e e₀ (U t) * distinguishedLift e₀ A *
        passiveTransport e₀ e (V t) = distinguishedLift e A := by
  intro f orb rows labels e e₀ fr U V
  obtain ⟨huv,hvu⟩ := principalInverse τ J₀ χ hχ M D q hDM fr row col
  exact ⟨huv,hvu,fun t => passiveTransport_spec e e₀ (U t) (V t) (huv t) (hvu t)⟩
#print axioms chosenRankedPassive
end
end Q484.MovingCompare
