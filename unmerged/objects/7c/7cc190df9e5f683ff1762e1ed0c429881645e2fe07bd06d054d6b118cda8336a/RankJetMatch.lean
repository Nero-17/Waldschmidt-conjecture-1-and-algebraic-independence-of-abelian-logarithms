import Q484.HeightFull.HValueCommonLaw
namespace Q484.HeightDisk
open Q484.HeightGrid
variable {F K : Type} [Field F] [NormedField K] [CharZero K]

theorem rankJetMatch {X Y b : ℕ → K} {g : K} (jet : HJet X Y b g)
    {σ : F →+* K} {S : PowerSeries F} {D : PowerSeries K}
    (hs : PowerSeries.map σ S = scalarSeries D)
    {u : Fin 3 → K} (hu : u = ![X 0,Y 0,b 0]) (q : K) :
    hValue (PowerSeries.map σ S * hExpSeries (hJetKernel X (b 0))) q =
      hValue (initialH D (u 0) (u 1) (u 2) g) q := by
  obtain ⟨hj,hx,hy,hb⟩ := initial_spec (X 0) (Y 0) (b 0) g
  have he : X = initialX (X 0) (Y 0) (b 0) g :=
    funext fun n => (jet.uniq hj hx.symm hy.symm hb.symm n).1
  rw [hs,hu]
  change _ = hValue (scalarSeries D * hExpSeries
    (hJetKernel (initialX (X 0) (Y 0) (b 0) g) (b 0))) q
  rw [← he]

#print axioms rankJetMatch
end Q484.HeightDisk
