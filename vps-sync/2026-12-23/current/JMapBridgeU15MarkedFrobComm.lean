import Q484Recovery052

namespace Q484.CrystalFull
open Filter Q484.Crystal MvPolynomial IsLocalRing
set_option maxHeartbeats 4800000

private theorem markedEvalPow {k : Type*} [Field k] (p r : ℕ)
    [Fact p.Prime] [CharP k p] (f : MvPolynomial Bool k)
    (fixed : ∀ m, (f.coeff m)^(p^r) = f.coeff m)
    (x y : Bool → k) (xy : ∀ j, y j = (x j)^(p^r)) :
    eval y f = (eval x f)^(p^r) := by
  let φ := iterateFrobenius k p r
  have hp : MvPolynomial.map φ f = f := by
    ext m
    rw [coeff_map]
    exact fixed m
  have hy : y = φ ∘ x := funext xy
  change eval y f = φ (eval x f)
  rw [MvPolynomial.eval₂_comp, ← MvPolynomial.eval_map, hp, hy]

/- U15comm after recovery052. Supply the actual reduced graph U of the
general endomorphism b, its field-of-definition coefficient identities,
and the geometric graph value law at good points. The latter must come
from the morphism on the chart, independently of the lifted units.
Instantiate σ by the residue Frobenius, ρ by crystalline pullback in the
same reference basis and discharge comp, act and frob by functoriality
and the two matrix identifications before the transport-F calculation. -/
theorem u15MarkedFrobComm {R : Type*} [CommRing R] [IsLocalRing R]
    [DecidableEq (ResidueField R)]
    (D : WeierstrassCurve (ResidueField R)) [D.toAffine.IsElliptic]
    [Infinite D.toAffine.Point] (U : Bool × Bool → MvPolynomial Bool R)
    (b σ : AddMonoid.End D.toAffine.Point)
    (gb : represents D (MvPolynomial.map (residue R) ∘ U) b)
    (p r : ℕ) [Fact p.Prime] [CharP (ResidueField R) p]
    (inj : Function.Injective σ)
    (power : ∀ z ≠ 0, ∀ j, affineCoords D.toAffine (σ z) j =
      (affineCoords D.toAffine z j)^(p^r))
    (fixed : ∀ t m, ((MvPolynomial.map (residue R) (U t)).coeff m)^(p^r) =
      (MvPolynomial.map (residue R) (U t)).coeff m)
    (values : ∀ z, z ≠ 0 → b z ≠ 0 →
      (∀ j, eval (affineCoords D.toAffine z) (MvPolynomial.map (residue R) (U (true,j))) ≠ 0) →
      ∀ j, affineCoords D.toAffine (b z) j =
        eval (affineCoords D.toAffine z) (MvPolynomial.map (residue R) (U (false,j))) /
        eval (affineCoords D.toAffine z) (MvPolynomial.map (residue R) (U (true,j))))
    {I : Type*} [Finite I] (x : I → D.toAffine.Point)
    {L : Type*} [Field L]
    (ρ : AddMonoid.End D.toAffine.Point → Matrix (Fin 2) (Fin 2) L)
    (comp : ∀ f g : AddMonoid.End D.toAffine.Point, ρ (f.comp g) = ρ g * ρ f)
    (A F₀ : Matrix (Fin 2) (Fin 2) L) (act : ρ b = A) (frob : ρ σ = F₀) :
    let T := MvPolynomial.map (residue R) ∘ U
    let good := fun z : D.toAffine.Point =>
      onGraph D.toAffine (fun j => T (false,j)) (fun j => T (true,j)) z (b z) ∧
      ∀ j : Bool, ∀ t : Bool → R, affineCoords D.toAffine z = residue R ∘ t →
        IsUnit (eval t (U (true,j)))
    (∃ y w, good y ∧ good w ∧ (∀ i, good (x i + w)) ∧
      (∀ z, good (z+y) ∨ good (z+w)) ∧
      (∀ i, b (σ (x i + w)) = σ (b (x i + w))) ∧
      (∀ i, b (σ (x i)) = σ (b (x i)))) ∧
    b.comp σ = σ.comp b ∧ Commute A F₀ := by
  intro T good
  have graph : ∀ᶠ z in cofinite,
      onGraph D.toAffine (fun j => T (false,j)) (fun j => T (true,j)) z (b z) := gb
  have shifted : ∀ᶠ z in cofinite,
      onGraph D.toAffine (fun j => T (false,j)) (fun j => T (true,j)) (σ z) (b (σ z)) :=
    inj.tendsto_cofinite.eventually graph
  have dense : ∀ᶠ z in cofinite, b (σ z) = σ (b z) := by
    filter_upwards [graph, shifted] with z hz hs
    have nz : b z ≠ 0 := hz.2.2.1
    have ns : σ (b z) ≠ 0 := fun h => nz (inj (h.trans (map_zero σ).symm))
    apply affineCoords_inj D.toAffine hs.2.2.1 ns
    funext j
    have ev (t : Bool × Bool) :
        eval (affineCoords D.toAffine (σ z)) (T t) =
          (eval (affineCoords D.toAffine z) (T t))^(p^r) :=
      markedEvalPow p r (T t) (fixed t) _ _ (power z hz.1)
    rw [hs.2.2.2 j, power (b z) nz j, hz.2.2.2 j, div_pow, ev, ev]
  have every (z : D.toAffine.Point) : b (σ z) = σ (b z) := by
    have shift : Function.Injective (fun t : D.toAffine.Point => z + t) :=
      fun _ _ h => add_left_cancel h
    have both : ∀ᶠ t in cofinite, b (σ (z+t)) = σ (b (z+t)) :=
      shift.tendsto_cofinite.eventually dense
    obtain ⟨t,ht,hzt⟩ := (dense.and both).exists
    simp only [map_add,ht] at hzt
    exact add_right_cancel hzt
  have eq : b.comp σ = σ.comp b := AddMonoidHom.ext every
  refine ⟨?_,eq,?_⟩
  · obtain ⟨y,w,gy,gw,marks,cover,_⟩ := recovery052 D U b gb x
    have lift (z : D.toAffine.Point) (h : z ≠ 0 ∧ b z ≠ 0 ∧ ∀ j : Bool,
        eval (affineCoords D.toAffine z) (MvPolynomial.map (residue R) (U (true,j))) ≠ 0 ∧
        ∀ t : Bool → R, affineCoords D.toAffine z = residue R ∘ t →
          IsUnit (eval t (U (true,j)))) : good z := by
      have den := fun j => (h.2.2 j).1
      exact ⟨⟨h.1,den,h.2.1,values z h.1 h.2.1 den⟩,fun j => (h.2.2 j).2⟩
    have translated (i : I) := every (x i + w)
    refine ⟨y,w,lift _ gy,lift _ gw,fun i => lift _ (marks i),
      fun z => (cover z).imp (lift _) (lift _),translated,?_⟩
    intro i
    have h := translated i
    simp only [map_add,every w] at h
    exact add_right_cancel h
  · change A * F₀ = F₀ * A
    rw [← act, ← frob, ← comp, ← comp, eq]

#print axioms u15MarkedFrobComm
end Q484.CrystalFull
