import Q484.HeightComplex.DyadicOutput

namespace Q484.Height
open Q484.QuantTheta Q484.Mixed Q484.CompareFull Q484.Main Q484.Arch Q484.Smooth Q484.Readout Q484.FourierCut Q484.ChartPhysical
open Q484.HeightFull MvPolynomial Filter Topology
open scoped Classical Matrix
set_option maxHeartbeats 4600000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
open Q484.Scales MarkedProjection ComplexFactor
variable {I K F : Type} [Fintype I] {J₀ : I → Type} [∀ i, Fintype (J₀ i)]
  [Field K] [Field F] [Algebra K F] {d k m : ℕ} [NeZero (m^k)]
local notation "G" => Multiplicative (Fin d → ZMod (m^k))
local notation "A₀" => JetIndex d (jetOrder m) × G
local notation "R₀" => Fin k × Fin ⌈(Q484.Scales.X m)^3⌉₊
local notation "U" => (Fin k × Fin ⌈(Q484.Scales.X m)^3⌉₊) × BoundedFrequency d m
theorem DyadicOutput.rescale {τ : F →+* ℂ} {ζ : F} {imag : K}
    {W : Fin d → Unit × P J₀ → MvPolynomial (Unit × P J₀) K}
    {M : Fin k → Matrix (Fin d) (Fin d) ℂ} {point point' : G → Unit → P J₀ → F}
    {w c : ℕ} {T C pack C₀ : ℝ}
    (h : DyadicOutput τ ζ imag W M point w c T C pack C₀)
    (hs : ∀ x t, ∃ a : Fˣ, ∀ j, point' x t j = (a:F) * point x t j) :
    DyadicOutput τ ζ imag W M point' w c T C pack C₀ := by
  have den (x : G) (t : Unit) (j : P J₀) : point' x t j ≠ 0 ↔ point x t j ≠ 0 := by
    obtain ⟨a,ha⟩ := hs x t
    rw [ha,mul_ne_zero_iff]
    exact and_iff_right a.ne_zero
  have base (x : G) (pol : MvPolynomial (Unit × P J₀) K) :
      orbitBaseJet (denom J₀) (point' x) pol = orbitBaseJet (denom J₀) (point x) pol :=
    orbitBaseJet_map _ (AlgEquiv.refl (R := K) F) _ _ (hs x) pol
  obtain ⟨q,D,b,H,l,n,hH,hD,hb,hψ,hd,hh,hl,hn,hp,hr,hg,hm,ht⟩ := h
  have jet (x : G) (u : U) :
      jetAtPoint (denom J₀) W q (point' x) u = jetAtPoint (denom J₀) W q (point x) u := by
    funext i
    simp only [jetAtPoint,den,base]
  refine ⟨q,D,b,H,l,n,hH,hD,hb,hψ,hd,hh,hl,hn,hp,hr,hg,hm,?_⟩
  simpa only [jet,den,base] using ht

#print axioms DyadicOutput.rescale
end Q484.Height
