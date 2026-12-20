import Q484.PositiveSection.RegisterPhysicalWordData

namespace Q484.PositiveSection
open Q484.FourierCut Q484.Criterion Q484.Tensor Q484.Scales Q484.Main Q484.Upper
open Q484.Smooth Q484.Stopping Q484.Corners Q484.Compression Q484.Readout Q484.Arch
open Q484.MovingCompare Filter Matrix
open scoped Classical Fin.CommRing
set_option Elab.async false
set_option diagnostics true
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency true

theorem registerPhysicalWords {m D : ℕ → ℕ} (scale : PaperScale m D)
    {k : ℕ} (hk : 0 < k) (d₀ g cc n : ℕ)
    (hd : k+180 ≤ d₀+2+(62*(g+1)+4)+130) :
    ∀ᶠ i in atTop, RegisterPhysicalWords (m i) k d₀ g cc n := by
  refine (letterMixInstalled scale hk (d₀+2+(62*(g+1)+4)+130) cc n
    (Fintype.card (Fin 1 × Letter (Fin n))) hd).mono ?_
  intro i run
  unfold RegisterPhysicalWords
  intro R a w₀ W J J₀ β d N G Y P₁ F₁ nz K T _ _ d' S₀ slot Ξ F raw U χ₀ ζ w
    hχ hζ hw hw' e₀ P₀ χ Q₀ A B I hcard hU hwords
  have hfin : (inferInstance : Fintype Y) =
      (inferInstance : Fintype (JetIndex d J₀ × G)) := Subsingleton.elim _ _
  have hdec : (inferInstance : DecidableEq Y) =
      (inferInstance : DecidableEq (JetIndex d J₀ × G)) := Subsingleton.elim _ _
  unfold inferInstance at hfin hdec
  rw [hfin, hdec] at hU hwords
  have h := run (K := K) (Ξ := Ξ) (S := F) (k₂ := d') P₀ F₁ (towerLetter slot) towerSign
    raw U (fun p : F => p) w χ ζ Q₀ (fun l _ _ => towerSign_eq l) hw hw' (fun _ => hχ)
    hζ hcard hU @hwords
  refine ⟨_, h.1, ?_⟩
  intro n' l' x digits hlen
  convert h.2 (n := n') (l := l') x digits hlen using 1 <;> congr! <;>
    try apply Subsingleton.elim

end Q484.PositiveSection

