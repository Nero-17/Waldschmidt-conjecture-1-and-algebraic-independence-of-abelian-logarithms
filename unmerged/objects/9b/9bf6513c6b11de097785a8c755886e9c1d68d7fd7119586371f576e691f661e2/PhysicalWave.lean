import Q484.MixedFull.PhysicalColumn
import Q484.Local.WaveShear

namespace Q484.Mixed
open Q484.Arch Q484.Smooth Q484.Local
variable {G F H : Type} [DecidableEq G] [CommRing F] [CommRing H] {d J : ℕ}
local notation "A₀" => (JetIndex d J × G)

theorem physical_wave (hJ : 0 < J) (A : Matrix A₀ A₀ F)
    (p : Equiv.Perm G) (σ : F →+* H) :
    (waveShear (Equiv.prodCongr (Equiv.refl (JetIndex d J)) p) (physicalize hJ A)).map σ =
      physicalize hJ ((waveShear (Equiv.prodCongr (Equiv.refl (JetIndex d J)) p) A).map σ) := by
  let B := waveShear (Equiv.prodCongr (Equiv.refl (JetIndex d J)) p) A
  have first : waveShear (Equiv.prodCongr (Equiv.refl (JetIndex d J)) p) (physicalize hJ A) =
      physicalize hJ B := by
    apply Matrix.ext
    intro i j
    simp [B, physicalize, physicalRegister, shiftedJet, globalJetOrder, waveShear,
      physicalColumn]
    <;> split_ifs <;> rfl
  rw [first]
  apply Matrix.ext
  intro i j
  exact physicalize_pair hJ B (B.map σ) (fun a b => σ a = b) (map_zero σ)
    (fun _ _ => rfl) i j

end Q484.Mixed
