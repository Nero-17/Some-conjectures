import Q494.Theta24Jet
import Q494.Theta24LimitCore
set_option maxRecDepth 100000
namespace Q494.Modular
open UpperHalfPlane Filter Topology
theorem theta24_ratio_limit :
    Tendsto (fun z : ℍ => theta24Ratio z - Eta.xOfU (sunU z)^18) atImInfty (𝓝 0) :=
  theta24_ratio_limit_of_jet thetaJet_vanishing
end Q494.Modular

