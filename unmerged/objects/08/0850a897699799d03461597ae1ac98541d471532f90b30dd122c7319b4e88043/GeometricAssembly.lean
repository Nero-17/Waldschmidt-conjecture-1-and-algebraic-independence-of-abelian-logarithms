import Q484.Refs25.GeometricSources
import Q484.Refs25.TorsionClosed
import Q484.Refs25.TorsionConcrete

namespace Q484.Refs25
open Q484.Local

theorem GeometricSources.toSources (r : GeometricSources) : Sources := by
  apply r.assemble
  · intro K _ _ L _ _ _ A s d k Z hz hd
    exact fw_baseDim A s d k Z hz hd
  · intro K _ _ L _ _ _ A s k d Y hy hd
    exact fw_components A s k d Y hy hd

#print axioms GeometricSources.toSources
end Q484.Refs25
