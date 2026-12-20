import Q484.Crystal.GraphExtension
namespace Q484.HeightFull
open Q484.Crystal MvPolynomial Filter
open scoped Classical
set_option maxHeartbeats 1000000
variable (W : WeierstrassCurve ℂ) [W.IsElliptic]
    (Regular : (W.toAffine.Point → W.toAffine.Point) → Prop)

/-- External input, Stacks 0BXZ in point coordinates. Its interpretation requires
the smooth projective cubic, with Regular denoting maps induced by morphisms.
A cofinite affine domain and regular coordinate formulas there are explicit. -/
def RankMilneExtension : Prop :=
  ∀ (U : Set W.toAffine.Point), Uᶜ.Finite →
  ∀ (h : W.toAffine.Point → W.toAffine.Point) (P Q : Bool → MvPolynomial Bool ℂ),
    (∀ x ∈ U, onGraph W.toAffine P Q x (h x)) →
    ∃ g, Regular g ∧ ∀ x ∈ U, g x = h x

variable (ext : RankMilneExtension W Regular)
    (P Q : Bool → MvPolynomial Bool ℂ)
    (dvd : planeEquation W ∣ planeCleared W (P false) (Q false) (P true) (Q true))
    (nz : ∀ i, ∃ x ∈ affineOpen W.toAffine, eval (affineCoords W.toAffine x) (Q i) ≠ 0)

include ext dvd nz in
theorem rankMilneExtension :
    ∃ g, Regular g ∧ ∀ x y, onGraph W.toAffine P Q x y → g x = y := by
  have partialMap (V : WeierstrassCurve ℂ) [V.IsElliptic]
      (e : W.map (RingHom.id ℂ) = V)
      (hn : ∀ i, ∃ x ∈ affineOpen V.toAffine, eval (affineCoords V.toAffine x) (Q i) ≠ 0) :
      ∃ U : Set V.toAffine.Point, Uᶜ.Finite ∧ ∃ h : V.toAffine.Point → V.toAffine.Point,
        ∀ x, (x ∈ U ↔ x ∈ affineOpen V.toAffine ∧
          ∀ i, eval (affineCoords V.toAffine x) (Q i) ≠ 0) ∧
        (x ∈ U → h x ∈ affineOpen V.toAffine ∧ ∀ i,
          affineCoords V.toAffine (h x) i =
            eval (affineCoords V.toAffine x) (P i) / eval (affineCoords V.toAffine x) (Q i)) := by
    subst V
    simpa using specialized_partial_map (RingHom.id ℂ) W P Q dvd (by simpa using hn)
  obtain ⟨U,hU,h,hh⟩ := partialMap W (by simp) nz
  obtain ⟨g,hg,he⟩ := ext U hU h P Q (by
    intro x hx
    obtain ⟨ha,hb⟩ := (hh x).1.mp hx
    exact ⟨ha,hb,(hh x).2 hx⟩)
  refine ⟨g,hg,?_⟩
  intro x y hy
  have hx := (hh x).1.mpr ⟨hy.1,hy.2.1⟩
  have hxy := (hh x).2 hx
  rw [he x hx]
  apply affineCoords_inj W.toAffine hxy.1 hy.2.2.1
  exact funext fun i => (hxy.2 i).trans (hy.2.2.2 i).symm

include ext dvd nz in
theorem rankMilneExtensionCofinite {X : Type} (ι : X → W.toAffine.Point) (f : X → X)
    (graph : ∀ᶠ x in cofinite, onGraph W.toAffine P Q (ι x) (ι (f x))) :
    ∃ g, Regular g ∧ ∀ᶠ x in cofinite, g (ι x) = ι (f x) := by
  obtain ⟨g,hg,he⟩ := rankMilneExtension W Regular ext P Q dvd nz
  exact ⟨g,hg,graph.mono fun _ hx => he _ _ hx⟩
#print axioms rankMilneExtensionCofinite
end Q484.HeightFull
