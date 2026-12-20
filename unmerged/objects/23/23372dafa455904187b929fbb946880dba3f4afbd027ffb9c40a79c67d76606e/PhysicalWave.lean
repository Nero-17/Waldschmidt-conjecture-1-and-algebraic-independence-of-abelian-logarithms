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
  apply Matrix.ext
  intro i j
  simp only [physicalize, physicalRegister, shiftedJet, Matrix.of_apply, globalJetOrder,
    Equiv.coe_fn_mk, Equiv.refl_apply, waveShear, Matrix.submatrix_apply, Matrix.map_apply,
    Equiv.prodCongr_apply, EmbeddingLike.apply_eq_iff_eq]
  split_ifs
  · simp only [physicalColumn, waveShear, Matrix.submatrix_apply, Matrix.map_apply,
      Equiv.prodCongr_apply, Equiv.refl_apply]
    split <;> simp
  · exact map_zero σ

end Q484.Mixed
