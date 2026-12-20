/-
Copyright (c) 2026 Josh Fitzhugh. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Josh Fitzhugh
-/
module

public import TaxicabEquilateral.Certificate

/-! # Checked finite order obstruction in dimension 2 -/

@[expose] public section

namespace TaxicabEquilateral.Certificates

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
-- Reconstruct the finite LRAT certificate; every proof term is checked by the kernel.
equilateral_certificate two
  (include_str "../../certificates/equilateral/two.json")
  (include_str "../../certificates/equilateral/two.cnf")
  (include_str "../../certificates/equilateral/two.lrat")

end TaxicabEquilateral.Certificates
