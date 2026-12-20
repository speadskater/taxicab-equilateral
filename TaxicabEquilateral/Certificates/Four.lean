/-
Copyright (c) 2026 Josh Fitzhugh. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Josh Fitzhugh
-/
module

public import TaxicabEquilateral.Certificates.FourProof10
public import TaxicabEquilateral.Certificate

/-! # Geometric interpretation of the checked four-dimensional certificate -/

@[expose] public section

namespace TaxicabEquilateral.Certificates

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
-- Reconstruct the finite LRAT certificate; every proof term is checked by the kernel.
equilateral_certificate four
  (include_str "../../certificates/equilateral/four.json")
  (include_str "../../certificates/equilateral/four.cnf")
  ""

end TaxicabEquilateral.Certificates
