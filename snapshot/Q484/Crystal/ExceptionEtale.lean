import Q484.CrystalFull.JetLabelCount

namespace Q484.Crystal
open Q484.CrystalFull Q484.Height IsLocalRing

/-- The geometric points of the lifted kernel, inside the original group. -/
theorem exception_etale_points {G H T : Type} [AddCommGroup G] [AddCommGroup H]
    [AddCommGroup T] {N : ℕ} (r : G →+ H)
    (e : killedBy N G ≃+ killedBy N H) (he : ∀ P, (e P).val = r P.val)
    (φ : H →+ T) (kill : ∀ y : φ.ker, N • y.val = 0) :
    ∃ L : AddSubgroup G, (∀ x, x ∈ L ↔ N • x = 0 ∧ φ (r x) = 0) ∧
      ∃ f : L ≃+ φ.ker, ∀ x, (f x).val = r x.val := by
  let L := killedBy N G ⊓ (φ.comp r).ker
  let f : L →+ φ.ker :=
    { toFun := fun x => ⟨r x.val, x.property.2⟩
      map_zero' := Subtype.ext (map_zero r)
      map_add' := fun x y => Subtype.ext (map_add r x.val y.val) }
  have inj : Function.Injective f := by
    intro x y h
    let a : killedBy N G := ⟨x.val, x.property.1⟩
    let b : killedBy N G := ⟨y.val, y.property.1⟩
    have eq : e a = e b := by
      apply Subtype.ext
      rw [he, he]
      exact congrArg (fun z : φ.ker => z.val) h
    exact Subtype.ext (congrArg (fun z : killedBy N G => z.val) (e.injective eq))
  have surj : Function.Surjective f := by
    intro y
    let b : killedBy N H := ⟨y.val, kill y⟩
    obtain ⟨a,ha⟩ := e.surjective b
    have hr : r a.val = y.val := (he a).symm.trans
      (congrArg (fun z : killedBy N H => z.val) ha)
    have hz : φ (r a.val) = 0 := by rw [hr]; exact y.property
    exact ⟨⟨a.val, a.property, hz⟩, Subtype.ext hr⟩
  exact ⟨L, fun _ => Iff.rfl, AddEquiv.ofBijective f ⟨inj,surj⟩, fun _ => rfl⟩

theorem exception_etale_kernel {K : Type} [Field K] [IsAlgClosed K] [DecidableEq K]
    (B : ValuationSubring K) [DecidableEq (ResidueField B)]
    (W : WeierstrassCurve B) (E : WeierstrassCurve K) [E.IsElliptic]
    (D : WeierstrassCurve (ResidueField B)) [D.IsElliptic]
    (he : W.map B.toSubring.subtype = E) (hd : W.map (residue B) = D)
    {N : ℕ} (unit : IsUnit (N : B))
    (countE : TraceTorsionCount.{0} (ringChar K))
    (countD : TraceTorsionCount.{0} (ringChar (ResidueField B)))
    {T : Type} [AddCommGroup T] (φ : D.toAffine.Point →+ T)
    (degree : N = Nat.card φ.ker) :
    ∃ r : E.toAffine.Point →+ D.toAffine.Point,
      TracePointResidue (B := ↥B) B.toSubring.subtype (residue B) E D r ∧
      ∃ L : AddSubgroup E.toAffine.Point, Nat.card L = N ∧
        (∀ x, x ∈ L ↔ N • x = 0 ∧ φ (r x) = 0) ∧
        ∃ f : L ≃+ φ.ker, ∀ x, (f x).val = r x.val := by
  obtain ⟨r,_,hr,e,he'⟩ := jetLabelCount B W E D he hd unit countE countD
  have kill (y : φ.ker) : N • y.val = 0 := by
    have hy : Nat.card φ.ker • y = 0 := card_nsmul_eq_zero'
    have h := congrArg φ.ker.subtype hy
    rw [map_nsmul,map_zero] at h
    rw [degree]
    exact h
  obtain ⟨L,hL,f,hf⟩ := exception_etale_points r e he' φ kill
  exact ⟨r,hr,L,(Nat.card_congr f.toEquiv).trans degree.symm,hL,f,hf⟩

#print axioms exception_etale_points
#print axioms exception_etale_kernel
end Q484.Crystal
