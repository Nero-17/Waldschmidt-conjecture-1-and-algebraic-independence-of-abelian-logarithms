import Q484.HeightFull.MarkedUnitSlopeWindow

namespace Q484.Height.MarkedUnit
variable {G L : Type} [AddCommGroup G] [NormedField L]

def windowAt (q : G) (t : Fin 3 → G) (X : G → L) (R : ℝ) (z : G) : Prop :=
  ∀ w ∈ slopeWindow q t, z+w ≠ 0 → ‖X (z+w)‖ ≤ R ∧ ‖X (-(z+w))‖ ≤ R

def pairWindow (q : G) (t : Fin 3 → G) (X : G → L) (R : ℝ) (u v : G) : Prop :=
  ∀ z, z = 0 ∨ z = u ∨ z = v ∨ z = u+v → windowAt q t X R z

theorem fourWindows (q : G) (t : Fin 3 → G) (X : G → L) (R : ℝ) (x y a b c d : G)
    (hxa : windowAt q t X R (x-a)) (hyb : windowAt q t X R (y-b))
    (hxyc : windowAt q t X R (x+y-c)) (hxd : windowAt q t X R (x-d))
    (hyd : windowAt q t X R (y-d)) (hxyd : windowAt q t X R (x+y-2•d))
    (had : windowAt q t X R (a-d)) (hbd : windowAt q t X R (b-d))
    (hcd : windowAt q t X R (c-2•d)) (hz : windowAt q t X R 0) :
    pairWindow q t X R (a-d) (x-a) ∧ pairWindow q t X R (b-d) (y-b) ∧
    pairWindow q t X R (x-d) (y-d) ∧ pairWindow q t X R (c-2•d) (x+y-c) := by
  have pair (u v : G) (hu : windowAt q t X R u) (hv : windowAt q t X R v)
      (hs : windowAt q t X R (u+v)) : pairWindow q t X R u v := by
    rintro z (rfl|rfl|rfl|rfl)
    · exact hz
    · exact hu
    · exact hv
    · exact hs
  exact ⟨pair _ _ had hxa (by rwa [show a-d+(x-a) = x-d by abel]),
    pair _ _ hbd hyb (by rwa [show b-d+(y-b) = y-d by abel]),
    pair _ _ hxd hyd (by rwa [show x-d+(y-d) = x+y-2•d by abel]),
    pair _ _ hcd hxyc (by rwa [show c-2•d+(x+y-c) = x+y-2•d by abel])⟩

#print axioms fourWindows
end Q484.Height.MarkedUnit
