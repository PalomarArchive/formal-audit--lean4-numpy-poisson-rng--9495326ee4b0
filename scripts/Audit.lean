module

public meta import Lean.Elab.Command
import all Palomar.Solution
import all Poisson
import all Poisson.Area
import all Poisson.Bins
import all Poisson.Constants
import all Poisson.Defs
import all Poisson.Events
import all Poisson.Geometry
import all Poisson.Integer
import all Poisson.Law
import all Poisson.Order
import all Poisson.Real
import all Poisson.Series
import all Poisson.Sweep

/-! Check the axiom dependencies of every declaration in the library and Solution. -/

open Lean Elab Command

namespace Audit

meta def permitted : List Name := [``propext, ``Classical.choice, ``Quot.sound]

meta def compared : List Name :=
  [``PTRSCertificate.integer_witness,
   ``PTRSCertificate.no_rational_scale,
   ``PTRSCertificate.root_correct,
   ``PTRSCertificate.obstruction_arithmetic,
   ``PTRSCertificate.no_vertical_repair,
   ``PTRSCertificate.low_ok,
   ``PTRSCertificate.low_strict,
   ``PTRSCertificate.high_ok,
   ``PTRSCertificate.high_strict,
   ``PTRSCertificate.heights_integrable,
   ``PTRSCertificate.area_signs,
   ``PTRSCertificate.no_common_scale,
   ``PTRSCertificate.wrong_returned_law,
   ``PTRSCertificate.series_le_hi,
   ``PTRSCertificate.exp_box_of_series,
   ``PTRSCertificate.wrong_law_of_series,
   ``PTRSCertificate.no_loss,
   ``PTRSCertificate.no_gain,
   ``PTRSCertificate.floor_between,
   ``PTRSCertificate.interpolated_height,
   ``PTRSCertificate.atlas_sweep]

elab "#audit" : command => do
  let env ← getEnv
  let mut seen : NameSet := {}
  for m in env.header.moduleNames, data in env.header.moduleData do
    if (`Poisson).isPrefixOf m || m == `Palomar.Solution then
      for c in data.constNames do
        seen := seen.insert c
        let axioms ← liftCoreM <| collectAxioms c
        unless axioms.all permitted.contains do
          throwError m!"{c} depends on {axioms}"
  for name in compared do
    unless seen.contains name do
      throwError m!"Missing theorem {name}"
    let axioms ← liftCoreM <| collectAxioms name
    logInfo m!"{name} uses {axioms}"

end Audit

#audit
